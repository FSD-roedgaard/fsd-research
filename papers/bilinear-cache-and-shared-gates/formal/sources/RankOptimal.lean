import RankDistance
import Mathlib.LinearAlgebra.Basis.VectorSpace
noncomputable section
open BigOperators
namespace C03Field
variable {F Ω ι : Type} [Field F]

/-- Construct a straight-line program with one gate per listed product.
    The same augmented span is retained throughout the computation. -/
theorem sum_run (I : Finset ι) (u v : ι → Ω → F) (S : Submodule F (Ω → F))
    {w} (hw : w ∈ S) (hu : ∀ i ∈ I, u i ∈ S) (hv : ∀ i ∈ I, v i ∈ S) :
    Run S I.card (w + ∑ i ∈ I, u i * v i) := by
  classical
  induction I using Finset.induction_on generalizing S w with
  | empty => simpa using Run.affine hw
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Finset.sum_insert hi,← add_assoc]
    refine Run.gate (hu i (by simp)) (hv i (by simp)) ?_
    exact ih _ ((grow S (u i * v i)).add_mem (old_mem _ _ hw) (new_mem ..))
      (fun j hj => old_mem _ _ (hu j (by simp [hj]))) (fun j hj => old_mem _ _ (hv j (by simp [hj])))

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [FiniteDimensional F X]

/-- r unrestricted gates suffice when a cached combination leaves rank r. -/
theorem rank_upper (W : Submodule F (Bil F X Y)) (M D : Bil F X Y) (hd : D ∈ W) :
    Run (start W) (Module.finrank F (LinearMap.range (M-D))) (ev M) := by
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
  have h := sum_run Finset.univ u v (start W) hw (fun i _ => hu i) (fun i _ => hv i)
  have he : ev D + ∑ i, u i * v i = ev M := by
    funext z
    have hb := B.sum_repr (R.rangeRestrict z.1)
    have hx := congrArg (fun t : LinearMap.range R => (t : Y →ₗ[F] F) z.2) hb
    have hx' : ∑ i, a i z.1 * b i z.2 = R z.1 z.2 := by
      simpa [a,b,Basis.coord_apply,Submodule.coe_sum,LinearMap.sum_apply] using hx
    change D z.1 z.2 + (∑ i, u i*v i) z = M z.1 z.2
    simp only [Finset.sum_apply,Pi.mul_apply,u,v,hx',R,LinearMap.sub_apply]
    abel
  simpa only [Finset.card_univ,Fintype.card_fin,he] using h

/-- The exact scalar circuit–rank equivalence for arbitrary finite fields.
    It includes finite extension fields and arbitrary use of cached wires. -/
theorem rank_distance_iff [Fintype F] [Fintype X] [Fintype Y]
    (W : Submodule F (Bil F X Y)) (M : Bil F X Y) (k : ℕ) :
    (∃ j ≤ k, Run (start W) j (ev M)) ↔
    ∃ D ∈ W, Module.finrank F (LinearMap.range (M-D)) ≤ k := by
  constructor
  · rintro ⟨j,hj,run⟩
    obtain ⟨D,hD,hd⟩ := rank_lower W M run
    exact ⟨D,hD,hd.trans hj⟩
  · rintro ⟨D,hD,hd⟩
    exact ⟨_,hd,rank_upper W M D hD⟩

#print axioms rank_distance_iff
end C03Field
