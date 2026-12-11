import Contact
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace C05Slope
open Real Filter C04Rate
open scoped Topology

/-- Total extension of the operational rate; only positive arguments enter the local theorem. -/
noncomputable def physicalRate (a : ℝ) : ℝ := if h : 0 ≤ a then rate a h else 0

theorem gap (a:ℝ) (ha:0<a) (hu:a<1) :
    0 ≤ physicalRate a - (log (8/5:ℝ)/log 2 - 2*a) ∧
    physicalRate a - (log (8/5:ℝ)/log 2 - 2*a) ≤ (25/4/log 2)*(a-1/5)^2 := by
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have upper := C04AnalyticUpper.entropy_upper C04Upper.log_upper a ha hu
  have lower := C05Contact.tangent a ha.le
  rw [physicalRate,dif_pos ha.le]
  refine ⟨sub_nonneg.mpr lower,?_⟩
  have h4 : log (4:ℝ)=2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have hleft : log (2*a) = log (8/5:ℝ)-2*log 2+log (5*a) := by
    rw [show 2*a=(8/5:ℝ)/4*(5*a) by ring,
      log_mul (by norm_num) (ne_of_gt (by positivity)),
      log_div (by norm_num) (by norm_num),h4]
  have hright : log (2*(1-a)) = log (8/5:ℝ)+log ((5/4)*(1-a)) := by
    rw [show 2*(1-a)=(8/5:ℝ)*((5/4)*(1-a)) by ring]
    exact log_mul (by norm_num) (ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr hu)))
  have t1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0<5*a by positivity)) ha.le
  have t2 := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (mul_pos (by norm_num : 0<(5/4:ℝ)) (sub_pos.mpr hu))) (sub_nonneg.mpr hu.le)
  apply le_trans (sub_le_sub_right upper _)
  rw [show C04AnalyticUpper.ent a/log 2-(log (8/5:ℝ)/log 2-2*a) =
      (C04AnalyticUpper.ent a-log (8/5:ℝ)+2*a*log 2)/log 2 by field_simp; ring]
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right lp).2
  unfold C04AnalyticUpper.ent
  rw [hleft,hright]
  nlinarith only [t1,t2]

/-- Actual unrestricted storage has the two-sided slope −2 at the interior contact. -/
theorem contact_slope : HasDerivAt physicalRate (-2) (1/5:ℝ) := by
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have hp : physicalRate (1/5) = log (8/5:ℝ)/log 2 - 2*(1/5:ℝ) := by
    rw [physicalRate,dif_pos (by norm_num), C05Contact.exact_fifth,C05Contact.contact_identity]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have cb : 0 < 25/4/log 2 := by positivity
  have near : ∀ᶠ x : ℝ in 𝓝 (1/5:ℝ), dist x (1/5) < c/(25/4/log 2) :=
    Metric.eventually_nhds_iff.mpr ⟨_,div_pos hc cb,fun _ h => h⟩
  filter_upwards [near, lt_mem_nhds (show 0 < (1/5:ℝ) by norm_num),
    gt_mem_nhds (show (1/5:ℝ) < 1 by norm_num)] with x hx h0 h1
  rw [Real.dist_eq] at hx
  have h := gap x h0 h1
  have e : physicalRate x - physicalRate (1/5) - (x-1/5) • (-2:ℝ) =
       physicalRate x - (log (8/5:ℝ)/log 2-2*x) := by rw [hp,smul_eq_mul];ring
  change ‖physicalRate x - physicalRate (1/5) - (x-1/5) • (-2:ℝ)‖ ≤ c*‖x-1/5‖
  rw [e,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.1]
  apply h.2.trans
  rw [← sq_abs (x-1/5),pow_two,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have aux := (lt_div_iff₀ cb).mp hx
  linarith

#print axioms gap
#print axioms contact_slope
end C05Slope
