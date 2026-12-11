import Agreement
import Mathlib.Data.Fin.Tuple.Basic
noncomputable section
open BigOperators
namespace C03Field
variable {F Ω : Type} [Field F]

theorem block_step {s k : ℕ} (S : Submodule F (Ω → F)) (u v : Fin s → Ω → F)
    (hu : ∀ i, u i ∈ S) (hv : ∀ i, v i ∈ S) {f}
    (run : Tables s (grow S (∑ i, u i*v i)) k f) : Tables s S (k+1) f := by
  classical
  let E : Fin (2*s) ≃ Fin (s+s) := finCongr (by omega)
  let U := fun i => Fin.append u v (E i)
  let G := fun (z : Tup F (2*s)) => ∑ i : Fin s, z (E.symm (Fin.castAdd s i)) * z (E.symm (Fin.natAdd s i))
  apply Tables.gate U G
  · intro i
    exact Fin.addCases (motive:=fun l => Fin.append u v l ∈ S)
      (fun j => by simpa only [Fin.append_left] using hu j)
      (fun j => by simpa only [Fin.append_right] using hv j) (E i)
  · have he : (fun x => G (fun i => U i x)) = ∑ i, u i*v i := by
      funext x; simp only [G,U,Equiv.apply_symm_apply,Fin.append_left,Fin.append_right,Finset.sum_apply,Pi.mul_apply]
    rw [he]; exact run

theorem block_sum {ι : Type} {s} (I : Finset ι) (u v : ι → Fin s → Ω → F)
    (S : Submodule F (Ω → F)) {w} (hw : w ∈ S)
    (hu : ∀ i ∈ I, ∀ j, u i j ∈ S) (hv : ∀ i ∈ I, ∀ j, v i j ∈ S) :
    Tables s S I.card (w + ∑ i ∈ I, ∑ j, u i j * v i j) := by
  classical
  induction I using Finset.induction_on generalizing S w with
  | empty => simpa using Tables.free (s:=s) hw
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_not_mem hi, Finset.sum_insert hi,← add_assoc]
    apply block_step S (u i) (v i) (hu i (by simp)) (hv i (by simp))
    exact ih _ ((grow S _).add_mem (old_mem _ _ hw) (new_mem ..))
      (fun j hj z => old_mem _ _ (hu j (by simp [hj]) z))
      (fun j hj z => old_mem _ _ (hv j (by simp [hj]) z))

theorem pack {r s k} (S : Submodule F (Ω → F)) (u v : Fin r → Ω → F)
    {w} (hw : w ∈ S) (hu : ∀ i, u i ∈ S) (hv : ∀ i, v i ∈ S) (hd : r ≤ s*k) :
    Tables s S k (w+∑ i,u i*v i) := by
  classical
  obtain ⟨E⟩ : Nonempty (Fin r ↪ (Fin k × Fin s)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hd)
  let pad (a : Fin r → Ω → F) (p : Fin k × Fin s) := ∑ i, if E i=p then a i else 0
  have mem (a) (h : ∀ i, a i ∈ S) (p) : pad a p ∈ S := by
    exact S.sum_mem (fun i _ => by split_ifs <;> first | exact h i | exact S.zero_mem)
  have prod (p) : pad u p * pad v p = pad (fun i => u i*v i) p := by
    by_cases hp : ∃ j, E j=p
    · obtain ⟨j,rfl⟩ := hp; simp [pad]
    · simp [pad,fun i => (not_exists.mp hp i)]
  have hs : (∑ p, pad (fun i => u i*v i) p) = ∑ i, u i*v i := by
    unfold pad; rw [Finset.sum_comm]; simp
  rw [← hs, Fintype.sum_prod_type]
  simp_rw [← prod]
  simpa using block_sum (s:=s) Finset.univ (fun i j => pad u (i,j)) (fun i j => pad v (i,j))
    S hw (fun _ _ _ => mem u hu _) (fun _ _ _ => mem v hv _)

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [FiniteDimensional F X]

theorem packed_rank_upper (W : Submodule F (Bil F X Y)) (M D : Bil F X Y) (hd : D∈W)
    {s k} (hr : Module.finrank F (LinearMap.range (M-D)) ≤ s*k) : Tables s (start W) k (ev M) := by
  classical
  let R := M-D
  letI : Module.Free F (LinearMap.range R) := by exact Module.Free.of_divisionRing F (LinearMap.range R)
  let B := Module.finBasis F (LinearMap.range R)
  let a := fun i => (B.coord i).comp R.rangeRestrict
  let b := fun i => ((B i : LinearMap.range R) : Y →ₗ[F] F)
  let u := fun i (z : X × Y) => a i z.1
  let v := fun i (z : X × Y) => b i z.2
  have hu (i) : u i ∈ start W := ⟨0,W.zero_mem,a i,0,0,by ext; simp [u,mixed]⟩
  have hv (i) : v i ∈ start W := ⟨0,W.zero_mem,0,b i,0,by ext; simp [v,mixed]⟩
  have hw : ev D ∈ start W := ⟨D,hd,0,0,0,by ext; simp [ev,mixed]⟩
  have h := pack (start W) u v hw hu hv hr
  have he : ev D + ∑ i, u i * v i = ev M := by
    funext z
    have hx := congrArg (fun t : LinearMap.range R => (t : Y →ₗ[F] F) z.2)
      (B.sum_repr (R.rangeRestrict z.1))
    have hx' : ∑ i, a i z.1 * b i z.2 = R z.1 z.2 := by
      simpa [a,b,Basis.coord_apply,Submodule.coe_sum,LinearMap.sum_apply] using hx
    change D z.1 z.2 + (∑ i, u i*v i) z = M z.1 z.2
    simp only [Finset.sum_apply,Pi.mul_apply,u,v,hx',R,LinearMap.sub_apply]
    abel
  simpa only [he] using h

theorem packed_exact_iff [Fintype F] [Fintype X] [Fintype Y]
    (W : Submodule F (Bil F X Y)) (M : Bil F X Y) (s k : ℕ) :
    Tables s (start W) k (ev M) ↔ ∃ D ∈ W, Module.finrank F (LinearMap.range (M-D)) ≤ s*k := by
  constructor
  · exact table_rank_lower W M
  · rintro ⟨D,hD,hd⟩; exact packed_rank_upper W M D hD hd

#print axioms packed_exact_iff
end C03Field
