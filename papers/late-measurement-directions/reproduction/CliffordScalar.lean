import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Exact real algebra for the scalar optimization after the quantum reduction.
    This file does not formalize Hilbert spaces, Kraus operators or the reduction. -/
namespace CliffordScalar
theorem ellipse_gap (h c v s q : ℝ) (hpos : 0 < h)
    (ellipse : v^2 + h*c^2 = 1) :
    h*(s^2+q^2/h-(q*c+s*v)^2) = (q*v-h*s*c)^2 := by
  field_simp [ne_of_gt hpos]
  linear_combination -(q^2+h*s^2)*ellipse

theorem tangent_gap (h c v b : ℝ) (ellipse : v^2+h*c^2=1)
    (boundary : (h+1)*b^2=1) :
    ((h+1)*b-h*c)^2-v^2 = h*(h+1)*(b-c)^2 := by
  linear_combination (h+1-h)*boundary - ellipse

theorem tangent_bound (h c v b s q : ℝ) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hc : c ≤ b) (hq : h*s ≤ q)
    (ellipse : v^2+h*c^2=1) (boundary : (h+1)*b^2=1) :
    q*c+s*v ≤ (q+s)*b := by
  have gap := tangent_gap h c v b ellipse boundary
  have ht : 0 ≤ (h+1)*b-h*c := by nlinarith [mul_nonneg hh (sub_nonneg.mpr hc)]
  have hgap : 0 ≤ h*(h+1)*(b-c)^2 :=
    mul_nonneg (mul_nonneg hh (by linarith)) (sq_nonneg _)
  have hv : v ≤ (h+1)*b-h*c := by
    by_contra! hbad
    have hprod := mul_pos (sub_pos.mpr hbad) (show 0 < v+((h+1)*b-h*c) by linarith)
    nlinarith
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hv),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hc)]

#print axioms ellipse_gap
#print axioms tangent_gap
#print axioms tangent_bound
end CliffordScalar
