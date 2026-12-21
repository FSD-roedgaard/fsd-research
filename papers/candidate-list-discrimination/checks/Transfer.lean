import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar transfer from the matrix estimates with
   ||O Z||² normalized to one. Here N is the real image
   of the label count. The operator inputs are hypotheses. -/
namespace ListComparison

theorem transfer {N u z r d w e : ℝ}
    (hu : 0 < u) (_hu1 : u < 1) (hn : 3 ≤ N)
    (_hz : 0 ≤ z) (he : e = (1+z)^2)
    (hr : r ≤ (N-1)*d) (hzr : z^2 ≤ r)
    (hw : w = (1+u)*r + u*(1+u) - u*e)
    (hgap : r + u*d ≤ u^2 + (1-u)*w) :
    (N-1)*(z+1-u)^2 + z^2 ≤ N-1 := by
  have hcost : (z+1-u)^2 + d ≤ 1 := by
    apply le_of_mul_le_mul_left _ hu
    rw [hw, he] at hgap
    linarith only [hgap, mul_le_mul_of_nonneg_left hzr (sq_nonneg u)]
  have hp : 0 ≤ N-1 := by linarith only [hn]
  linarith only [mul_le_mul_of_nonneg_left hcost hp, hzr, hr]

#print axioms transfer
end ListComparison
