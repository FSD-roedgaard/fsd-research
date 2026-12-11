import CompileUpper

namespace C03Compile
open C01 C02Compile HammingUpper
open scoped BigOperators

/-- Coordinate form of a binary radius-k cover by the row span of G. -/
def Covers {m b : Nat} (G : Fin b → Fin m → F) (k : Nat) : Prop :=
  ∀ w : Fin m → F, ∃ a : Fin b → F, ∃ E : Finset (Fin m), E.card ≤ k ∧
    ∀ i, w i = (∑ j, a j * G j i) + if i ∈ E then 1 else 0

theorem decode_identity {m b k : Nat} {G : Fin b → Fin m → F} (cov : Covers G k)
    (w : Fin m → F) :
    ∃ a : Fin b → F, ∃ E : Finset (Fin m), E.card ≤ k ∧ ∀ x : Fin m → F,
      ∑ i, w i * x i = (∑ j, a j * ∑ i, G j i * x i) + (∑ i ∈ E, x i) := by
  classical
  obtain ⟨a,E,hE,h⟩ := cov w
  refine ⟨a,E,hE,?_⟩
  intro x
  simp_rw [h,add_mul,Finset.sum_mul]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  · simp only [Finset.mul_sum,mul_assoc]
  · simp only [ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter]
    simp

/-- Every witnessed linear covering code yields actual stored wires and
    unrestricted C01.Run gate programs at the promised physical areas. -/
theorem compile {m b k : Nat} (G : Fin b → Fin m → F) (cov : Covers G k) :
    feasible m k b := by
  classical
  let cell (j : Fin b) (x : Cube (pairN m)) := ∑ i, G j i * enc (prodAt m i x)
  let C := storeList (fun j => wire (cell j))
  let S := withCache (Aff _) C
  have cs : Closed S := cacheClosed (affClosed _) C
  refine ⟨C,by simp [C,storeList],?_⟩
  intro w
  obtain ⟨a,E,hE,h⟩ := decode_identity cov (fun i => enc (coord m w i))
  let cached := fun x => ∑ j, a j * cell j x
  let fresh := fun x => ∑ i ∈ E, enc (prodAt m i x)
  have c : S (wire cached) := free_sum cs Finset.univ _ (fun j =>
    constant_select cs _ (cached_mem (affClosed _) C (storeList_mem (fun j => wire (cell j)) j)) _)
  have f : Can S E.card (wire fresh) := by
    apply charged_sum cs E
    intro i
    obtain ⟨U,ru,hu⟩ := prodCan m i
    obtain ⟨V,rv,hv⟩ := runSim ru (fun _ hp => raw_mem C hp)
    exact ⟨V,rv,by simpa only [wire_enc] using hv _ hu⟩
  have out : pairQ m w = bx (wire cached) (wire fresh) := by
    rw [← addwire]
    funext x
    change pairQ m w x = dec (cached x + fresh x)
    rw [← dec_enc (pairQ m w x),query_sum]
    exact congrArg dec (h (fun i => enc (prodAt m i x)))
  exact ⟨E.card,hE,out ▸ freeShift cs (hp:=c) f⟩

/-- Compile a general covering parity-check map. Its syndrome columns need
    only provide a correction of weight at most k for each syndrome. -/
theorem syndrome_compile {m k : Nat} {A : Type} [AddCommGroup A] [Module F A]
    (H : (Fin m → F) →ₗ[F] A)
    (correction : ∀ y : A, ∃ E : Finset (Fin m), E.card ≤ k ∧
      H (fun i => if i ∈ E then 1 else 0) = y) :
    feasible m k (m - Module.finrank F A) := by
  classical
  have surj : Function.Surjective H := by
    intro y; obtain ⟨E,_,hE⟩ := correction y; exact ⟨_,hE⟩
  have rank : Module.finrank F A + Module.finrank F (LinearMap.ker H) = m := by
    have h := H.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj] at h
    simpa using h
  rw [show m - Module.finrank F A = Module.finrank F (LinearMap.ker H) by omega]
  let B := Module.finBasis F (LinearMap.ker H)
  let G := fun j => (B j).val
  apply compile G
  intro w
  obtain ⟨E,hk,hE⟩ := correction (H w)
  let e : Fin m → F := fun i => if i ∈ E then 1 else 0
  let z : LinearMap.ker H := ⟨w-e, by
    change H (w-e) = 0
    rw [map_sub,show H e = H w from hE,sub_self]⟩
  refine ⟨B.repr z,E,hk,?_⟩
  intro i
  have eqn := congrArg (fun v : LinearMap.ker H => v.val i) (B.sum_repr z)
  change (↑(∑ j, (B.repr z) j • B j) : Fin m → F) i = (w-e) i at eqn
  rw [Submodule.coe_sum,Finset.sum_apply] at eqn
  change (∑ j, B.repr z j * G j i) = w i - e i at eqn
  rw [eqn]
  exact (sub_add_cancel (w i) (e i)).symm

#print axioms syndrome_compile

#print axioms decode_identity
#print axioms compile
end C03Compile
