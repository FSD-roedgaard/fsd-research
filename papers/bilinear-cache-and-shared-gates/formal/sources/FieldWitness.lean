import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
open BigOperators
namespace C03Field
variable {F Ω : Type} [Field F]

/-- Add the one newly calculated wire to the whole free linear span. -/
def grow (S : Submodule F (Ω → F)) (g : Ω → F) : Submodule F (Ω → F) where
  carrier := {f | ∃ w ∈ S, ∃ a : F, f = w + a • g}
  zero_mem' := ⟨0,S.zero_mem,0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨w,hw,a,rfl⟩ ⟨v,hv,b,rfl⟩
    exact ⟨w+v,S.add_mem hw hv,a+b, by rw [add_smul]; abel⟩
  smul_mem' := by
    rintro t _ ⟨w,hw,a,rfl⟩
    exact ⟨t • w,S.smul_mem t hw,t*a, by rw [smul_add,smul_smul]⟩

theorem old_mem (S : Submodule F (Ω → F)) (g : Ω → F) : S ≤ grow S g := by
  intro f hf
  exact ⟨f,hf,0,by simp⟩

theorem new_mem (S : Submodule F (Ω → F)) (g : Ω → F) : g ∈ grow S g :=
  ⟨0,S.zero_mem,1,by simp⟩

/-- A straight-line program with k multiplications. Each operand can see
    every current wire, including the outputs of earlier multiplications. -/
inductive Run : Submodule F (Ω → F) → ℕ → (Ω → F) → Prop where
  | affine {S f} : f ∈ S → Run S 0 f
  | gate {S k f u v} : u ∈ S → v ∈ S → Run (grow S (u*v)) k f → Run S (k+1) f

variable [Fintype F] [Fintype Ω]

def mass (ψ : AddChar F ℂ) (target f : Ω → F) : ℂ := ∑ x, ψ (f x - target x)

theorem split_mul (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (w d u v : F) :
    (Fintype.card F : ℂ) * ψ (w + d*u*v) =
      ∑ a : F, ∑ b : F, ψ ((w + d*a*v) + b*(u-a)) := by
  classical
  calc
    _ = ∑ a : F, ψ (w + d*a*v) * (if u = a then (Fintype.card F : ℂ) else 0) := by
      simp [mul_ite, mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [AddChar.map_add_eq_mul]
      rw [← Finset.mul_sum, AddChar.sum_mulShift _ hp, sub_eq_zero]; split_ifs <;> simp

theorem step_witness (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (target : Ω → F)
    (S : Submodule F (Ω → F)) (hc : ∀ c:F, (fun _ : Ω => c) ∈ S)
    {u v} (hu : u ∈ S) (hv : v ∈ S) {f} (hf : f ∈ grow S (u*v)) :
    ∃ w ∈ S, ‖mass ψ target f‖ ≤ (Fintype.card F : ℝ) * ‖mass ψ target w‖ := by
  classical
  obtain ⟨w,hw,d,rfl⟩ := hf
  let t (a b : F) : Ω → F := w + (d*a) • v + b • u + (fun _ => -(b*a))
  have ht (a b) : t a b ∈ S :=
    S.add_mem (S.add_mem (S.add_mem hw (S.smul_mem _ hv)) (S.smul_mem _ hu)) (hc _)
  have he : (Fintype.card F : ℂ) * mass ψ target (w+d • (u*v)) =
      ∑ a : F, ∑ b : F, mass ψ target (t a b) := by
    unfold mass
    rw [Finset.mul_sum]
    calc
      _ = ∑ x : Ω, ∑ a : F, ∑ b : F, ψ ((t a b x) - target x) := by
        apply Finset.sum_congr rfl
        intro x _
        convert split_mul ψ hp (w x-target x) d (u x) (v x) using 1
        · congr 2; change w x+d*(u x*v x)-target x = _; ring
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          congr 1; change w x + d*a*v x + b*u x + -(b*a) - target x = _; ring
      _ = _ := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
  let p : F × F := Classical.choose (Finset.exists_max_image Finset.univ
    (fun ab : F × F => ‖mass ψ target (t ab.1 ab.2)‖) Finset.univ_nonempty)
  have hm (a b : F) : ‖mass ψ target (t a b)‖ ≤ ‖mass ψ target (t p.1 p.2)‖ :=
    (Classical.choose_spec (Finset.exists_max_image Finset.univ
      (fun ab : F × F => ‖mass ψ target (t ab.1 ab.2)‖) Finset.univ_nonempty)).2 (a,b) (by simp)
  refine ⟨t p.1 p.2,ht ..,?_⟩
  have hnorm := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_mul,Complex.norm_natCast] at hnorm
  have hbound : ‖∑ a : F, ∑ b : F, mass ψ target (t a b)‖ ≤
      ∑ _a : F, ∑ _b : F, ‖mass ψ target (t p.1 p.2)‖ := by
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => hm a b)))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hbound
  exact le_of_mul_le_mul_left (hnorm.le.trans hbound) (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card F)

/-- General finite-field correlation witness, for any starting space of raw
    wires, arbitrary cached functions and arbitrary exact target. -/
theorem run_witness (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (t : Ω → F)
    {S k f} (run : @Run F Ω _ S k f) (hc : ∀ c:F, (fun _ : Ω => c) ∈ S) :
    ∃ w ∈ S, ‖mass ψ t f‖ ≤ (Fintype.card F : ℝ)^k * ‖mass ψ t w‖ := by
  induction run with
  | affine h => exact ⟨_,h,by simp⟩
  | @gate S k f u v hu hv _ ih =>
    obtain ⟨w,hw,hle⟩ := ih (fun c => old_mem _ _ (hc c))
    obtain ⟨r,hr,hle'⟩ := step_witness ψ hp t S hc hu hv hw
    refine ⟨r,hr,hle.trans ?_⟩
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hle' (by positivity)

#print axioms run_witness
end C03Field
