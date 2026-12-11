import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuadraticDecision.Posterior
open scoped BigOperators

-- Once a row is written in positive and negative orientation, normalization
-- is a quadratic equation in its single coordinate.
theorem rowPolynomial {A B z : ℝ} (hz : z ≠ 0) (hn : A*z + B/z = 1) :
    A*z^2 - z + B = 0 := by
  field_simp [hz] at hn
  linear_combination hn

theorem twoRoots {A B u v w : ℝ} (huv : u ≠ v)
    (hu : A*u^2-u+B = 0) (hv : A*v^2-v+B = 0)
    (hw : A*w^2-w+B = 0) : w = u ∨ w = v := by
  by_cases hwu : w = u
  · exact Or.inl hwu
  by_cases hwv : w = v
  · exact Or.inr hwv
  exfalso
  have h₁ : (u-v) * (A*(u+v)-1) = 0 := by linear_combination hu-hv
  have h₂ : (u-w) * (A*(u+w)-1) = 0 := by linear_combination hu-hw
  have z₁ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr huv)
  have z₂ := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr (Ne.symm hwu))
  have hh : A*(v-w)=0 := by linear_combination z₁-z₂
  have hA := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (Ne.symm hwv))
  rw [hA] at z₁
  linarith

-- The finite table can have arbitrarily many columns or rows.
theorem orientedTableTwoRows {ι α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (n : β → ℝ) (z : ι → ℝ) (hz : ∀ i, z i ≠ 0)
    (rowSum : ∀ i, (∑ j, p j*z i) + (∑ j, n j/z i) = 1)
    (i₀ i₁ : ι) (hne : z i₀ ≠ z i₁) :
    ∀ i, z i = z i₀ ∨ z i = z i₁ := by
  have h : ∀ i, (∑ j, p j)*(z i)^2-z i+(∑ j,n j) = 0 := by
    intro i
    apply rowPolynomial (hz i)
    simpa only [Finset.sum_mul, Finset.sum_div] using rowSum i
  intro i
  exact twoRoots hne (h i₀) (h i₁) (h i)

theorem twoRowsComplement {u v : ℝ} (hd : u ≠ v)
    (eqp : u*(1-u)=v*(1-v)) : v=1-u := by
  have h : (u-v)*(1-u-v)=0 := by linear_combination eqp
  linarith [(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hd)]

#print axioms rowPolynomial
#print axioms twoRoots
#print axioms orientedTableTwoRows
#print axioms twoRowsComplement
end QuadraticDecision.Posterior
