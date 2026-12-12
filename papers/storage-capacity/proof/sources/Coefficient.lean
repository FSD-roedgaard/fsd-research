import Conclusion
namespace C06
open Real Filter C06Limit
open scoped Topology

private theorem unfold_gap (g : ℝ) (hg : 0<g) (hu : g<1) :
    2*log 2*(1-binaryEntropy ((1-g)/2)) =
      log (1-g^2)+g*log ((1+g)/(1-g)) := by
  have hm : 0<1-g := by linarith
  have hp : 0<1+g := by linarith
  have h2:=Real.log_pos (by norm_num : 1<(2:ℝ))
  unfold binaryEntropy
  rw [show 1-(1-g)/2=(1+g)/2 by ring, show 1-g^2=(1-g)*(1+g) by ring,
    log_mul hm.ne' hp.ne',log_div hp.ne' hm.ne',log_div hm.ne' (by norm_num),
    log_div hp.ne' (by norm_num)]
  field_simp [h2.ne']
  ring

private theorem sandwich (g : ℝ) (hg : 0<g) (hu : g<1) :
    (2/(1+g)-1/(1-g^2)) ≤ 2*log 2*((1-binaryEntropy ((1-g)/2))/g^2) ∧
    2*log 2*((1-binaryEntropy ((1-g)/2))/g^2) ≤ (2/(1-g)-1) := by
  have hm : 0<1-g := by linarith
  have hp : 0<1+g := by linarith
  have hs : 0<1-g^2 := by nlinarith
  have ht := div_pos hp hm
  have hg2 := pow_pos hg 2
  rw [←mul_div_assoc, unfold_gap g hg hu, le_div_iff₀ hg2, div_le_iff₀ hg2]
  constructor
  · have e : (2/(1+g)-1/(1-g^2))*g^2 =
        (1-(1-g^2)⁻¹)+g*(1-((1+g)/(1-g))⁻¹) := by
      rw [inv_div]
      field_simp [hp.ne',hs.ne']
      ring
    rw [e]
    exact add_le_add (one_sub_inv_le_log_of_pos hs)
      (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht) hg.le)
  · have e : (2/(1-g)-1)*g^2 =
        (1-g^2-1)+g*((1+g)/(1-g)-1) := by
      field_simp [hm.ne']
      ring
    rw [e]
    exact add_le_add (log_le_sub_one_of_pos hs)
      (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) hg.le)

/-- Right-hand threshold coefficient in the gap variable g = 1 - 2a. -/
theorem entropy_coefficient :
    Tendsto (fun g : ℝ => (1-binaryEntropy ((1-g)/2))/g^2)
      (𝓝[>] 0) (𝓝 (1/(2*log 2))) := by
  have hg : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : ∀ c : ℝ, Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 c) := fun _ => tendsto_const_nhds
  have lo : Tendsto (fun g : ℝ => 2/(1+g)-1/(1-g^2)) (𝓝[>] 0) (𝓝 1) := by
    have h:=((hc 2).div ((hc 1).add hg) (by norm_num)).sub
      ((hc 1).div ((hc 1).sub (hg.pow 2)) (by norm_num))
    norm_num at h
    simpa only [one_div] using h
  have hi : Tendsto (fun g : ℝ => 2/(1-g)-1) (𝓝[>] 0) (𝓝 1) := by
    have h:=((hc 2).div ((hc 1).sub hg) (by norm_num)).sub (hc 1)
    norm_num at h
    exact h
  have around := Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)
  have mid : Tendsto (fun g : ℝ => 2*log 2*((1-binaryEntropy ((1-g)/2))/g^2))
      (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [around] with g h
      exact (sandwich g h.1 h.2).1
    · filter_upwards [around] with g h
      exact (sandwich g h.1 h.2).2
  have h2:=Real.log_pos (by norm_num : 1<(2:ℝ))
  apply (mid.div_const (2*log 2)).congr'
  filter_upwards with g
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The value on g > 1 is a totalization outside the physical domain. -/
noncomputable def rateAtGap (g : ℝ) :=
  if h : 0≤(1-g)/2 then C04Rate.rate ((1-g)/2) h else 0

/-- The coefficient of the unrestricted physical storage rate. -/
theorem rate_coefficient :
    Tendsto (fun g : ℝ => rateAtGap g / g^2)
      (𝓝[>] 0) (𝓝 (1/(2*log 2))) := by
  apply entropy_coefficient.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with g h
  have hp : 0 ≤ (1-g)/2 := by linarith [h.2]
  have hu : (1-g)/2 ≤ 1/2 := by linarith [h.1]
  rw [rateAtGap,dif_pos hp, entropy_rate _ hp hu]

#print axioms entropy_coefficient
#print axioms rate_coefficient
end C06
