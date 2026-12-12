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

end C03Compile
