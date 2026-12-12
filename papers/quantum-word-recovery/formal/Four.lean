/-
The four-coordinate support after taking traces.
No hypotheses about optimality beyond the listed score inequalities.
The existence of the positive polynomial measurement and the quantum
realization of the matching example are proved separately.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FSDV06.Four
open Finset
noncomputable section
def slope : ℝ := 4 + 2 * Real.sqrt 3

theorem support (X : Type) [Fintype X] (mass hit contrast : X → ℝ)
    (D a : ℝ)
    (hn : ∑ x, mass x = 1)
    (hs : ∑ x, hit x ≤ D)
    (hc : ∑ x, contrast x = 4 * (1 - 2 * a))
    (h : ∀ x, -(1 + Real.sqrt 3) * mass x +
        ((2 + Real.sqrt 3) / 4) * contrast x ≤ hit x) :
    1 - D ≤ slope * a := by
  have g := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, hc] at g
  unfold slope
  linarith

theorem contact : slope * ((1 - Real.sqrt 3 / 2) / 2) = 1/2 := by
  unfold slope
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem least (k : ℝ)
    (h : 1/2 ≤ k * ((1 - Real.sqrt 3 / 2) / 2)) : slope ≤ k := by
  have root := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have pos : 0 < (1 - Real.sqrt 3 / 2) / 2 := by nlinarith
  apply le_of_mul_le_mul_right _ pos
  rw [contact]
  exact h

theorem price (m z k u v : ℝ) (hp : 0 < k)
    (hc : m^2 ≤ k * z) :
    0 ≤ z * u^2 + 2 * m * u * v + k * v^2 := by
  apply nonneg_of_mul_nonneg_right _ hp
  nlinarith only [sq_nonneg (m*u+k*v), mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg u)]

#print axioms support
#print axioms contact
#print axioms least
#print axioms price
end
end FSDV06.Four
