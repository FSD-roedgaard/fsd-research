import Distribution

noncomputable section
namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {F I T : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
variable [Fintype T] [DecidableEq T]

def dotL (v : T → F) : Row T F := ∑ j, v j • LinearMap.proj j

theorem dot_apply (v w : T → F) : dotL v w = ∑ i, v i*w i := by
  simp [dotL,LinearMap.sum_apply]

private theorem dot_zero (v : T → F) : dotL v = 0 ↔ v=0 := by
  constructor
  · intro h
    funext i
    have H := DFunLike.congr_fun h (unit i)
    simpa [dot_apply,unit,Pi.single_apply] using H
  · rintro rfl
    simp [dotL]

def hits {X : Type*} [Fintype X] (u : X → (T → F)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun z => u z=0)).card

theorem fourier_sum {X : Type*} [Fintype X] (u : X → T → F)
    (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) :
    (∑ v : T → F, ∑ z : X, ψ (dotL v (u z))) = (hits u:ℂ)*Fintype.card (T→F) := by
  classical
  rw [Finset.sum_comm]
  have H (z : X) : (∑ v, ψ (dotL v (u z))) = if u z=0 then (Fintype.card (T→F):ℂ) else 0 := by
    have comm (v : T → F) : dotL v (u z) = dotL (u z) v := by simp [dot_apply,mul_comm]
    simp_rw [comm]
    rw [orth ψ hp, dot_zero]; split_ifs <;> rfl
  simp_rw [H]
  rw [← Finset.sum_filter]
  simp [hits,nsmul_eq_mul]

def flatValues (f : I → F → F) (C : I → T → F) (eqs : List (Eqn I F)) (a b : Raw I F)
    (E : Raw I F →ₗ[F] (T→F)) (g : Raw I F → T→F) (z : Domain eqs a b) : T → F :=
  output f C E g z.val.1 z.val.2

theorem peak_upper (eqs : List (Eqn I F)) :
    ∃ J : Finset I, J.card ≤ eqs.length ∧ ∀ (a b : Raw I F)
      (f : I → F → F) (C : I → T → F) (E : Raw I F →ₗ[F] (T→F)) (g : Raw I F → T→F) (cap : I → ℕ),
      (∀ i t, Nat.card {v : F // f i v=t} ≤ cap i) →
      hits (flatValues f C eqs a b E g) * Fintype.card (T→F) * Fintype.card (Raw I F)
        ≤ Fintype.card (Domain eqs a b) * ∑ v : T→F, capProduct (dotL v) C J cap := by
  classical
  obtain ⟨J,hJ,hw⟩ := raw_flat_spectral (V:=T→F) eqs
  refine ⟨J,hJ,?_⟩
  intro a b f C E g cap hcap
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let u := flatValues f C eqs a b E g
  let z (v : T→F) := ∑ w, ψ (dotL v (u w))
  have H := fourier_sum u ψ hp
  change (∑ v, z v) = _ at H
  have bounds (v : T→F) := hw a b ψ hp (dotL v) f C E g cap hcap
  have tri := norm_sum_le (Finset.univ : Finset (T→F)) z
  rw [H,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at tri
  have bound : (hits u:ℝ) * Fintype.card (T→F) * Fintype.card (Raw I F)
      ≤ Fintype.card (Domain eqs a b) * ∑ v, (capProduct (dotL v) C J cap:ℝ) := by
    calc
      _ ≤ (∑ v, ‖z v‖) * Fintype.card (Raw I F) := mul_le_mul_of_nonneg_right tri (by positivity)
      _ ≤ _ := by rw [Finset.sum_mul,Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => bounds i)
  exact_mod_cast bound

#print axioms peak_upper
end C04Geometry
