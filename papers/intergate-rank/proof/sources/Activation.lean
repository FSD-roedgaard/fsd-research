import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
The input is an activation decision tree with two counters. The first is an outstanding
pivot-rank requirement. The second counts designated independent operand rows on
remaining gates. Inactive gates erase at most the number of designated rows that
they own. The derivation of this representation from circuit syntax is written.
-/
namespace C06Activation

noncomputable section

inductive Plan : ℕ → ℕ → ℝ → Prop where
  | done : Plan 0 0 1
  | active {r t a : ℕ} {u : ℝ} (ha : a ≤ 2) (next : Plan r t u) :
      Plan r (t+a) u
  | inactive {r t a s : ℕ} {v : ℝ} (ha : a ≤ 2) (bound : r ≤ s+a)
      (next : Plan s t v) : Plan r (t+a) (v/2)
  | pivot {r t a s l : ℕ} {u v : ℝ} (ha : a ≤ 2) (h1 : r ≤ s+1)
      (h0 : r ≤ l+1+a) (act : Plan s t u) (ina : Plan l t v) :
      Plan r (t+a) ((u+v/2)/2)

def q : ℝ := Real.sqrt (34/27)

theorem qsq : q^2=34/27 := Real.sq_sqrt (by norm_num)

theorem q_ge : 10/9 ≤ q := by
  have h : 0 ≤ q := Real.sqrt_nonneg _
  nlinarith [qsq]

theorem step {a : ℕ} (ha : a ≤ 2) :
    ((1:ℝ)+(4/3)^a/2)/2 ≤ 3/4*q^a := by
  interval_cases a
  · norm_num
  · norm_num; linarith [q_ge]
  · rw [qsq]; norm_num

theorem erase {a : ℕ} (ha : a ≤ 2) : (4/3:ℝ)^a/2 ≤ 1 := by
  interval_cases a <;> norm_num

theorem shift {s r a : ℕ} (h : r ≤ s+a) :
    (3/4:ℝ)^s ≤ (3/4)^r*(4/3)^a := by
  have h' : (3/4:ℝ)^(s+a) ≤ (3/4)^r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have eqn : (3/4:ℝ)^(s+a)*(4/3)^a = (3/4)^s := by
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  exact eqn ▸ mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (4/3:ℝ)^a)

theorem estimate {r t : ℕ} {u : ℝ} (v : Plan r t u) : u ≤ (3/4:ℝ)^r*q^t := by
  have hq : 1 ≤ q := by linarith [q_ge]
  have hq0 : 0 < q := by linarith
  induction v with
  | done => norm_num
  | @active r t a u _ _ ih =>
      rw [pow_add, ← mul_assoc]
      exact ih.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
  | @inactive r t a s v ha h _ ih =>
      have ia := ih.trans (mul_le_mul_of_nonneg_right (shift h) (by positivity : 0 ≤ q^t))
      have e := mul_le_mul_of_nonneg_left (erase ha) (by positivity : 0 ≤ (3/4:ℝ)^r*q^t)
      have d := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=a) hq) (by positivity : 0 ≤ (3/4:ℝ)^r*q^t)
      rw [pow_add]
      linarith
  | @pivot r t a s l u v ha h1 h0 _ _ i1 i0 =>
      have ia := i1.trans (mul_le_mul_of_nonneg_right (shift h1) (by positivity : 0 ≤ q^t))
      rw [add_assoc] at h0
      have ib := i0.trans (mul_le_mul_of_nonneg_right (shift h0) (by positivity : 0 ≤ q^t))
      rw [pow_add] at ib
      have ec := mul_le_mul_of_nonneg_left (step ha) (by positivity : 0 ≤ (3/4:ℝ)^r*q^t)
      rw [pow_add]
      linarith

theorem penalty {r : ℕ} {u : ℝ} (v : Plan r r u) (hu : 0 ≤ u) :
    u^2 ≤ (17/24:ℝ)^r := by
  have hp := pow_le_pow_left₀ hu (estimate v) 2
  rw [← mul_pow, pow_right_comm, mul_pow, qsq] at hp
  norm_num at hp
  exact hp

#print axioms estimate
#print axioms penalty
end
end C06Activation
