import Direction
import AnalyticUpper
import Upper
namespace C05Contact
open C01 C04Fiber C04Rate Real Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem finite (m k : ℕ) :
    (m:ℝ)*log (8/5:ℝ) ≤ (C03Rate.optimum m k+2*(k:ℝ))*log 2 := by
  classical
  obtain ⟨C,hC,works⟩ := C03Rate.attains m k
  have h := C05Direction.physical C (fun _ => k) works
  simp only [Finset.sum_const,Finset.card_univ,cube_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hC] at h
  have he := Real.log_le_log (by positivity : 0 < (2:ℝ)^m*(1/4:ℝ)^k) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at he
  simp only [log_pow] at he
  have h4 : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  have h8 : log (8:ℝ)=3*log 2 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num
  rw [log_div (by norm_num) (by norm_num),log_one,h4,zero_sub,log_div (by norm_num) (by norm_num),h4] at he
  rw [log_div (by norm_num) (by norm_num),h8]
  linarith only [he]

/-- A supporting line for the actual unrestricted circuit optimum. -/
theorem tangent (a:ℝ) (ha:0≤a) :
    log (8/5:ℝ)/log 2-2*a ≤ rate a ha := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (rate_limit a ha)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have lp := log_pos (by norm_num : 1<(2:ℝ))
  have fl : (⌊a*(m:ℝ)⌋₊:ℝ) ≤ a*m := Nat.floor_le (mul_nonneg ha mp.le)
  have H := finite m ⌊a*(m:ℝ)⌋₊
  change _ ≤ (C03Rate.optimum m ⌊a*(m:ℝ)⌋₊:ℝ)/m
  apply (le_div_iff₀ mp).2
  apply (mul_le_mul_iff_of_pos_right lp).mp
  have e : (log (8/5:ℝ)/log 2-2*a)*(m:ℝ)*log 2 = m*log (8/5:ℝ)-2*(a*m)*log 2 := by field_simp;ring
  rw [e]
  nlinarith only [H,mul_le_mul_of_nonneg_right fl lp.le]

theorem contact_identity :
    C04AnalyticUpper.ent (1/5:ℝ)/log 2 = log (8/5:ℝ)/log 2-2*(1/5:ℝ) := by
  have lp : log (2:ℝ) ≠ 0 := (log_pos (by norm_num)).ne'
  have h4 : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  have h8 : log (8:ℝ)=3*log 2 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num
  unfold C04AnalyticUpper.ent
  rw [show 1-(1/5:ℝ)=4/5 by norm_num,show 2*(1/5:ℝ)=2/5 by norm_num,show 2*(4/5:ℝ)=8/5 by norm_num,
      log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),h8]
  field_simp;ring

/-- The first interior rate equality for unrestricted preprocessing and online gates. -/
theorem exact_fifth :
    rate (1/5:ℝ) (by norm_num) = C04AnalyticUpper.ent (1/5:ℝ)/log 2 := by
  exact le_antisymm (C04AnalyticUpper.entropy_upper C04Upper.log_upper _ (by norm_num) (by norm_num))
    (contact_identity ▸ tangent (1/5) (by norm_num))

#print axioms finite
#print axioms tangent
#print axioms exact_fifth
end
end C05Contact
