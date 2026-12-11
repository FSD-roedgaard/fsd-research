import Endpoint
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Ring.Pow

noncomputable section
namespace C04Schedule
open C04Endpoint

def scale (u : ℕ) : ℕ := 2^u
def block (u : ℕ) : ℕ := scale u ^ 2
def iterations (u : ℕ) : ℕ := scale u * (2*u+4)
def base (u : ℕ) : ℝ := 1 + (scale u : ℝ)⁻¹
def costExp (u : ℕ) : ℕ := 2*u+4 + 4*iterations u

theorem scale_pos (u : ℕ) : 0 < scale u := by unfold scale; positivity

theorem choose_block (A n : ℕ) : (((A*n).choose n : ℕ) : ℝ) ≤ (4*(A:ℝ))^n := by
  by_cases hn : n=0
  · subst n; simp
  have hp : 0<n := Nat.pos_of_ne_zero hn
  have fac : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have first := Nat.choose_le_pow_div (α:=ℝ) n (A*n)
  have second := Nat.pow_le_choose (α:=ℝ) n (2*n)
  rw [show 2*n+1-n = n+1 by omega] at second
  have thirdNat := Nat.choose_le_two_pow (2*n) n (by omega)
  have third : (((2*n).choose n : ℕ) : ℝ) ≤ (4:ℝ)^n := by
    have eqn : (2:ℕ)^(2*n)=4^n := by rw [pow_mul]; norm_num
    rw [eqn] at thirdNat
    exact_mod_cast thirdNat.le
  have mid : (n:ℝ)^n / n.factorial ≤ (4:ℝ)^n := by
    apply le_trans _ (second.trans third)
    apply div_le_div_of_nonneg_right _ fac.le
    push_cast
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  calc
    _ ≤ ((A*n:ℕ):ℝ)^n/n.factorial := first
    _ = (A:ℝ)^n*((n:ℝ)^n/n.factorial) := by push_cast; rw [mul_pow]; ring
    _ ≤ (A:ℝ)^n*4^n := mul_le_mul_of_nonneg_left mid (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem base_gt (u : ℕ) : 1 < base u := by
  have p : 0 < (scale u : ℝ) := by exact_mod_cast scale_pos u
  unfold base
  linarith [inv_pos.mpr p]

theorem base_le (u : ℕ) : base u ≤ 2 := by
  have p : 1 ≤ (scale u : ℝ) := by exact_mod_cast scale_pos u
  have inv : (scale u : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 p
  unfold base
  linarith

theorem base_power (u : ℕ) : (2:ℝ) ≤ (base u) ^ scale u := by
  have p : 0 < (scale u : ℝ) := by exact_mod_cast scale_pos u
  have h := one_add_mul_le_pow (a:=(scale u:ℝ)⁻¹) (by linarith [inv_pos.mpr p] : -2 ≤ (scale u:ℝ)⁻¹) (scale u)
  simpa [base,p.ne',one_add_one_eq_two] using h

theorem grid_threshold (u n : ℕ) :
    (clip (base u)-1)*((block u*n : ℕ):ℝ) ≤ 2*n := by
  have p : 0 < (scale u : ℝ) := by exact_mod_cast scale_pos u
  have be : 0 < base u := lt_trans zero_lt_one (base_gt u)
  have id : (clip (base u)-1)*(2*base u)*(scale u:ℝ)^2 = 1 := by
    unfold clip base
    field_simp
    ring
  unfold block
  push_cast
  have nonneg : 0 ≤ (clip (base u)-1)*(scale u:ℝ)^2 := by
    exact mul_nonneg (sub_nonneg.mpr (clip_gt (base_gt u)).le) (sq_nonneg _)
  have bound : (clip (base u)-1)*(scale u:ℝ)^2 ≤ 2 := by
    nlinarith [mul_nonneg nonneg (show 0 ≤ 2*base u-1 by linarith [base_gt u])]
  calc
    _ = ((clip (base u)-1)*(scale u:ℝ)^2)*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)

theorem large_denominator (u n : ℕ) :
    ((16:ℝ)*(block u:ℝ))^n ≤ (base u)^(iterations u*n) := by
  have bp := base_power u
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) bp (2*u+4)
  have e : (2:ℝ)^(2*u+4) = 16*(block u:ℝ) := by
    unfold block scale
    push_cast
    rw [pow_add, Nat.mul_comm 2 u,pow_mul]
    ring
  rw [e,←pow_mul] at h
  unfold iterations
  rw [pow_mul _ _ n]
  exact pow_le_pow_left₀ (by positivity) h n

theorem schedule_epsilon (u n : ℕ) :
    2*((block u*n).choose n:ℝ) / (base u)^(iterations u*n) ≤ 2/(4:ℝ)^n := by
  have bn : 0 < base u := lt_trans zero_lt_one (base_gt _)
  have large := large_denominator u n
  have choose := choose_block (block u) n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*(4*(block u:ℝ))^n)*4^n := by gcongr
    _ = 2*((16:ℝ)*(block u:ℝ))^n := by rw [mul_assoc,←mul_pow]; ring_nf
    _ ≤ _ := by linarith only [large]

theorem schedule_peak {u n w : ℕ} (nn : 0<n) (wp : 0<w) (wm : w≤block u*n) :
    |peak (block u*n) n (iterations u*n) (base u) (w:ℝ)| ≤ 2/(4:ℝ)^n := by
  have bl : 0 < block u := by unfold block; exact pow_pos (scale_pos u) _
  exact (peak_grid (h:=iterations u*n) (base_gt u) (Nat.mul_pos bl nn)
    (grid_threshold u n) wp wm).trans (schedule_epsilon u n)

theorem schedule_norm {u n : ℕ} :
    (((2*(block u*n)+n).choose n : ℕ) : ℝ) * (10:ℝ)^(iterations u*n)
        ≤ 2^(costExp u*n) := by
  rw [show 2*(block u*n)+n = (2*block u+1)*n by ring]
  have h := choose_block (2*block u+1) n
  have bl : (1:ℝ) ≤ block u := by exact_mod_cast (one_le_pow₀ (show 1 ≤ scale u from scale_pos u) : 1 ≤ scale u^2)
  have e : (2:ℝ)^(2*u+4) = 16*(block u:ℝ) := by
    unfold block scale
    push_cast
    rw [pow_add, Nat.mul_comm 2 u,pow_mul]
    ring
  have small : 4*((2*block u+1:ℕ):ℝ) ≤ (2:ℝ)^(2*u+4) := by rw [e]; push_cast; linarith
  calc
    _ ≤ ((2:ℝ)^(2*u+4))^n*((2:ℝ)^4)^(iterations u*n) := by
      apply mul_le_mul (h.trans (pow_le_pow_left₀ (by positivity) small _))
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add]; unfold costExp; congr 1; ring

theorem sq_le_pow {u : ℕ} (hu : 4 ≤ u) : u^2 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have aux : (k-2)*(k-2)+2*k ≤ 2^k := by
      have ke : k-2+2=k := by omega
      nlinarith
    have ke : k-2+2=k := by omega
    nlinarith

/-- An explicit power-of-two block large enough for every reciprocal gate gap. -/
theorem choose_schedule (d : ℕ) : ∃ u, d*(costExp u+2) ≤ block u ∧
    1 + iterations u < block u := by
  let u := 64*(d+1)
  have hu : 4 ≤ u := by dsimp [u]; omega
  have us := sq_le_pow hu
  change u^2 ≤ scale u at us
  have su : 1 ≤ scale u := scale_pos u
  have small : d*(2*u+6) ≤ (scale u)^2/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have a : d*(2*u+6)*2 ≤ u^2 := by dsimp [u]; nlinarith
    exact a.trans (us.trans (by nlinarith))
  have big : (8*d)*(2*u+4) ≤ scale u := by
    apply le_trans _ us
    dsimp [u]; nlinarith
  have half : (d*(4*(scale u*(2*u+4))))*2 ≤ scale u^2 := by
    calc
      _ = ((8*d)*(2*u+4)) *scale u := by ring
      _ ≤ scale u*scale u := Nat.mul_le_mul_right _ big
      _ = _ := by ring
  have hg : d*(costExp u+2) ≤ block u := by
    unfold costExp iterations block
    have ss := Nat.mul_div_le (scale u^2) 2
    have twice :
      2 * (d*(2*u+6)) ≤ scale u^2 := by omega
    nlinarith [half]
  have v : 2*u+5 ≤ scale u := by nlinarith [us]
  refine ⟨u,hg,?_⟩
  unfold block iterations
  nlinarith [Nat.mul_le_mul_right (scale u) v]

#print axioms choose_block
#print axioms schedule_epsilon
#print axioms schedule_peak
#print axioms schedule_norm
#print axioms choose_schedule
end C04Schedule
end
