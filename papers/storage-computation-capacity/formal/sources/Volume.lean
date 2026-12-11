import SparseConverse
import Mathlib.Data.Nat.Choose.Bounds

namespace C04Volume
open C01 Real Filter C04SparseConverse
open scoped Topology

/-- Quantitative one-sided Stirling estimate using only logarithm inequalities. -/
theorem factorial_bound (k : ℕ) (hk : 0<k) :
    log (k.factorial : ℝ) ≤ (k:ℝ)*log k-k+1+log k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k;norm_num
    have kp : 0<(k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero z)
    have plus : 0<(k:ℝ)+1 := by positivity
    have p := Real.one_sub_inv_le_log_of_pos (div_pos plus kp)
    rw [inv_div,log_div plus.ne' kp.ne'] at p
    have f : 1-(k:ℝ)/(k+1)=1/(k+1) := by field_simp
    rw [f,div_le_iff₀ plus] at p
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    push_cast
    nlinarith only [p,ih (Nat.pos_of_ne_zero z)]

theorem lower (m k : ℕ) (pk : 0<k) (lt : k<m) :
    1+log (1-(k:ℝ)/m)-(1+log k)/(k:ℝ) ≤ log (m.choose k : ℝ)/k-log ((m:ℝ)/k) := by
  have kp : 0<(k:ℝ) := by exact_mod_cast pk
  have mp : 0<(m:ℝ) := by exact_mod_cast (pk.trans lt)
  have ep : (0:ℝ)<(m:ℝ)-k := by exact_mod_cast (sub_pos.mpr (show (k:ℤ)<m by exact_mod_cast lt))
  have natbd := Nat.pow_le_choose (α:=ℝ) k m
  have cas : ((m+1-k : ℕ) : ℝ)=(m:ℝ)+1-k := by rw [Nat.cast_sub (by omega),Nat.cast_add_one]
  rw [cas] at natbd
  have a : ((m:ℝ)-k)^k / k.factorial ≤ (m.choose k:ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ep.le (by linarith) k) (by positivity)).trans natbd
  have l := log_le_log (div_pos (pow_pos ep _) (by positivity)) a
  have f := factorial_bound k pk
  rw [log_div (by positivity) (by positivity),log_pow] at l
  have ratio : 1-(k:ℝ)/m=((m:ℝ)-k)/m := by field_simp
  rw [ratio,log_div ep.ne' mp.ne',log_div mp.ne' kp.ne',
    le_sub_iff_add_le,le_div_iff₀ kp]
  have e : ((1+log (k:ℝ))/(k:ℝ))*k = 1+log k := div_mul_cancel₀ _ kp.ne'
  nlinarith only [l,f,e]

theorem log_fraction : Tendsto (fun x : ℝ => (1+log x)/x) atTop (𝓝 0) := by
  have ll := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop)
  have ll0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp Real.tendsto_log_atTop)
  have z := ll0.add ll
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x x0
  simp [Function.comp_def,exp_neg,exp_log x0,div_eq_mul_inv,add_mul]

theorem sparse_choose (m k : ℕ → ℕ)
    (grow : Tendsto k atTop atTop) (sparse : Tendsto (fun i => (m i:ℝ)/k i) atTop atTop)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i : ℕ in atTop,
      1-ε ≤ log ((m i).choose (k i):ℝ)/(k i)-log ((m i:ℝ)/k i) := by
  have small : Tendsto (fun i => (k i:ℝ)/m i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using (tendsto_inv_atTop_zero.comp sparse)
  have lt1 : Tendsto (fun i => 1-(k i:ℝ)/m i) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub small
  have lg : Tendsto (fun i => log (1-(k i:ℝ)/m i)) atTop (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp lt1
  have lk := log_fraction.comp (tendsto_natCast_atTop_atTop.comp grow)
  have l1 : Tendsto (fun i => 1+log (1-(k i:ℝ)/m i)-(1+log (k i))/(k i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sub_zero,add_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).add lg).sub lk
  filter_upwards [grow.eventually_ge_atTop 1,sparse.eventually_gt_atTop 1,
    l1.eventually_const_le (by linarith : 1-ε<1)] with i pk ra l
  have kp : 0<k i := by omega
  have km : (k i:ℝ)<m i := by simpa using (lt_div_iff₀ (show (0:ℝ)<k i by exact_mod_cast kp)).mp ra
  exact l.trans (lower _ _ kp (by exact_mod_cast km))

/-- Join the actual circuit converse to any physical construction losing o(k)
    log-volume, preserving exactly which construction hypothesis remains. -/
theorem two_sided (m k : ℕ → ℕ) (grow : Tendsto k atTop atTop)
    (sparse : Tendsto (fun i => (m i:ℝ)/k i) atTop atTop)
    (cover : ∀ ε : ℝ, 0<ε → ∀ᶠ i : ℕ in atTop,
      log ((m i).choose (k i):ℝ) - ε*(k i) ≤ ((m i:ℝ)-C03Rate.optimum (m i) (k i))*log 2) :
    Tendsto (fun i => (((m i:ℝ)-C03Rate.optimum (m i) (k i))*log 2)/(k i)-log ((m i:ℝ)/k i)) atTop (𝓝 1) := by
  have pos : ∀ᶠ i : ℕ in atTop, 0<k i ∧ 0<m i := by
    filter_upwards [grow.eventually_ge_atTop 1,sparse.eventually_gt_atTop 1] with i k1 rt
    refine ⟨by omega,?_⟩
    by_contra! h
    have mz : m i=0 := Nat.eq_zero_of_le_zero h
    rw [mz] at rt;norm_num at rt
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have hl := sparse_choose m k grow sparse (show 0<ε/3 by positivity)
  have hu := sparse_operational_converse m k pos sparse (show 0<ε/3 by positivity)
  filter_upwards [hl,hu,cover (ε/3) (by positivity),pos] with i l u c pm
  have kp : (0:ℝ)<k i := by exact_mod_cast pm.1
  have cc := div_le_div_of_nonneg_right c kp.le
  rw [sub_div,mul_div_cancel_right₀ _ kp.ne'] at cc
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms factorial_bound
#print axioms sparse_choose
#print axioms two_sided
end C04Volume
