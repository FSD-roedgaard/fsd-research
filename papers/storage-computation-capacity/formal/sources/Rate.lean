import Fiber
import DenseRate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace C04Rate
open C01 Filter Real
open scoped Topology

/-- The actual limiting fraction of physical cache cells. -/
noncomputable def rate (a : ℝ) (ha : 0≤a) : ℝ := (C03Dense.rate_exists a ha).choose

theorem rate_limit (a : ℝ) (ha : 0≤a) :
    Tendsto (fun n : ℕ => C03Dense.used a n / n) atTop (𝓝 (rate a ha)) :=
  (C03Dense.rate_exists a ha).choose_spec.1

theorem finite_dual (a q : ℝ) (ha : 0≤a) (hq : 1/2≤q) (hu : q≤1)
    (n : ℕ) :
    n*(log 2 + 2*a*log q - log (1+q)) ≤ C03Dense.used a n * log 2 := by
  have pos : 0<q := by linarith
  let k := ⌊a*n⌋₊
  obtain ⟨C,hC,works⟩ := C03Rate.attains n k
  have h := C04Fiber.physical C works q hq hu
  have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^n*q^(2*k)) h
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,hC] at hlog
  have klt : (k:ℝ) ≤ a*n := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
  have negq := Real.log_nonpos pos.le hu
  have ls := mul_le_mul_of_nonpos_right klt negq
  change _ ≤ (C03Rate.optimum n k : ℝ)* log 2
  nlinarith [ls]

theorem dual (a q : ℝ) (ha : 0≤a) (hq : 1/2≤q) (hu : q≤1) :
    (log 2 + 2*a*log q - log (1+q))/log 2 ≤ rate a ha := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (rate_limit a ha)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  apply (le_div_iff₀ hn0).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : 1<(2:ℝ)))).mpr
  simpa only [mul_comm _ (n:ℝ)] using finite_dual a q ha hq hu n

/-- Binary-entropy branch of the capped signed-pair converse. -/
theorem entropy_branch (a : ℝ) (hl : 1/6≤a) (hu : a≤1/4) :
    1 + ((2*a)*log (2*a)+(1-2*a)*log (1-2*a))/log 2 ≤
      rate a (by linarith) := by
  let x := 2*a
  have hx : 0<x := by dsimp [x];linarith
  have hhalf : x≤1/2 := by dsimp [x];linarith
  have more : 1/3≤x := by dsimp [x];linarith
  have tpos : 0<1-x := by linarith
  let q := x/(1-x)
  have qlo : 1/2≤q := (le_div_iff₀ tpos).mpr (by linarith)
  have qhi : q≤1 := (div_le_iff₀ tpos).mpr (by linarith)
  have qp : 1+q=1/(1-x) := by dsimp [q];field_simp [tpos.ne']
  have ht := dual a q (by linarith) qlo qhi
  rw [qp,Real.log_div one_ne_zero tpos.ne',log_one] at ht
  change (log 2 + x*log (x/(1-x)) - (0-log (1-x)))/log 2 ≤ _ at ht
  rw [Real.log_div hx.ne' tpos.ne'] at ht
  convert ht using 1
  change 1+(x*log x+(1-x)*log (1-x))/log 2 =
    (log 2+x*(log x-log (1-x))-(0-log (1-x)))/log 2
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']; ring

theorem dual_positive (a q : ℝ) (ha : 0≤a) (hq : 0<q)
    (hu : q<1) (hgap : 4*a<q) :
    0 < log 2 + 2*a*log q - log (1+q) := by
  have z : (0:ℝ) < 1+q := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0<2/(1+q) by positivity)
  rw [Real.log_div (by norm_num) z.ne',inv_div] at h1
  have h2 := Real.one_sub_inv_le_log_of_pos hq
  have hh := mul_le_mul_of_nonneg_left h2 (show 0≤2*a by positivity)
  have pos : 0 < (1-q)*(q-4*a)/(2*q) := div_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hgap)) (by positivity)
  have eq : 1-(1+q)/2+2*a*(1-q⁻¹)=(1-q)*(q-4*a)/(2*q) := by field_simp;ring
  linarith

/-- The capped raw-decoder argument gives linearly many cells below density 1/4. -/
theorem quarter (a : ℝ) (ha : 0≤a) (hquarter : a<1/4) : 0<rate a ha := by
  let q := (1+max (1/2:ℝ) (4*a))/2
  have hmin : 1/2 ≤ max (1/2:ℝ) (4*a) := le_max_left ..
  have hmax : 4*a ≤ max (1/2:ℝ) (4*a) := le_max_right ..
  have hsmall : max (1/2:ℝ) (4*a)<1 := max_lt (by norm_num) (by linarith)
  have lower : (1/2:ℝ) ≤ q := by dsimp [q];linarith
  have upper : q<1 := by dsimp [q];linarith
  apply lt_of_lt_of_le _ (dual a q ha lower upper.le)
  apply div_pos _ (Real.log_pos (by norm_num))
  apply dual_positive a q ha (by linarith) upper
  dsimp [q];linarith

/-- Uniform natural-log lower bound on actual storage whenever the probability
    bound for one physical fiber is an exponentially small quantity. -/
theorem exponential_transfer (a : ℝ) (ha : 0≤a) {u c : ℝ} (hc : 0<c)
    (bound : ∀ᶠ n : ℕ in atTop,
      (1:ℝ) ≤ 2^(C03Rate.optimum n ⌊a*n⌋₊)*(c*Real.exp (-(n:ℝ)*u))) :
    u/log 2 ≤ rate a ha := by
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have lc := tendsto_const_div_atTop_nhds_zero_nat (Real.log c)
  have lim : Tendsto (fun n : ℕ => (u-Real.log c/n)/Real.log 2)
      atTop (𝓝 (u/Real.log 2)) := by
    simpa using (tendsto_const_nhds.sub lc).div_const (Real.log 2)
  apply le_of_tendsto_of_tendsto lim (rate_limit a ha)
  filter_upwards [bound,eventually_ge_atTop (1:ℕ)] with n h hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have lg := Real.log_le_log (by norm_num : (0:ℝ)<1) h
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at lg
  apply (le_div_iff₀ hn0).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ logpos).mpr
  change _ ≤ (C03Rate.optimum n ⌊a*n⌋₊ : ℝ)*log 2
  have hcancel : (log c/(n:ℝ))*n = log c := div_mul_cancel₀ _ hn0.ne'
  nlinarith only [lg,hcancel]

/-- Any two tail exponents survive addition with their smaller exponent. -/
theorem sum_transfer (a : ℝ) (ha : 0≤a) {u v c d : ℝ}
    (hc : 0<c) (hd : 0<d) (A B : ℕ → ℝ)
    (bound : ∀ᶠ n : ℕ in atTop, 1 ≤ (2:ℝ)^(C03Rate.optimum n ⌊a*n⌋₊)*(A n+B n))
    (tailA : ∀ᶠ n : ℕ in atTop, A n ≤ c*exp (-(n:ℝ)*u))
    (tailB : ∀ᶠ n : ℕ in atTop, B n ≤ d*exp (-(n:ℝ)*v)) :
    min u v / log 2 ≤ rate a ha := by
  apply exponential_transfer a ha (add_pos hc hd)
  filter_upwards [bound,tailA,tailB] with n hb hA hB
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  apply add_le_add
  · exact hA.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (min_le_left u v) (neg_nonpos.mpr (Nat.cast_nonneg n)))) hc.le)
  · exact hB.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (min_le_right u v) (neg_nonpos.mpr (Nat.cast_nonneg n)))) hd.le)

#print axioms dual
#print axioms entropy_branch
#print axioms quarter
#print axioms sum_transfer
end C04Rate
