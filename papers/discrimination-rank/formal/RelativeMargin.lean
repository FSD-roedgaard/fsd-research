import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace RelativeMargin

theorem weightedSquare {d f X Z : ℝ} (hd : 0 < d) (hf : 0 < f) :
    (d*f)/(d+f)*(X-Z)^2 ≤ d*X^2+f*Z^2 := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (add_pos hd hf)).2
  nlinarith [sq_nonneg (d*X+f*Z)]

theorem spectralFloor {t δ : ℝ} (ht : -δ ≤ t) (hc : δ ≤ 1/2) :
    (1-δ)^2 ≤ 1-δ^2+2*t+2*t^2 := by
  nlinarith [mul_nonneg (show 0 ≤ t+δ by linarith)
    (show 0 ≤ 1+t-δ by linarith)]

theorem perQuestion {a v c : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (ha1 : a ≤ 1) (heq : c^2+2*c=1)
    (hg : v - c * min v (1-v) ≤ a) :
    v ≤ 2*a-a^2 := by
  have mono (b:ℝ) (hb : b ≤ a) : 2*b-b^2 ≤ 2*a-a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a-b by linarith)
                          (show 0 ≤ 2-a-b by linarith)]
  by_cases h : v ≤ 1-v
  · rw [min_eq_left h] at hg
    apply le_trans _ (mono _ hg)
    have hh : (1-c)^2*v ≤ (1-c)^2/2 :=
      by nlinarith [mul_nonneg (sq_nonneg (1-c)) (show 0 ≤ 1/2-v by linarith)]
    nlinarith [mul_nonneg hv (show 0 ≤ 1-2*c-(1-c)^2*v by nlinarith)]
  · rw [min_eq_right (le_of_not_ge h)] at hg
    apply le_trans _ (mono _ hg)
    have h1 : (1+c)^2=2 := by nlinarith
    have h2 : 0 ≤ (1-v)*(1-(1+c)^2*(1-v)) := by
      apply mul_nonneg (by linarith)
      rw [h1]
      linarith
    nlinarith

theorem relativeScalarConstant : (Real.sqrt 2-1)^2+2*(Real.sqrt 2-1)=1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

#print axioms weightedSquare
#print axioms spectralFloor
#print axioms perQuestion
#print axioms relativeScalarConstant
end RelativeMargin
