import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Explicit approximation of a zero Hamming weight on an integer grid.
    The roots remove small positive weights. A normalized Chebyshev recurrence
    suppresses all remaining weights; no imported approximation theorem is used. -/
noncomputable section
namespace C04Endpoint

def roots (w : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => roots w n * (1 - w / (n+1))

def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cheb x (n+1) - cheb x n

def clip (B : ℝ) := (B+B⁻¹)/2

def peak (m t h : ℕ) (B w : ℝ) :=
  (roots w t * cheb (clip B - 2*w/m) h) / cheb (clip B) h

theorem roots_zero (t : ℕ) : roots 0 t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [roots,ih]

theorem energy (x : ℝ) (n : ℕ) :
    cheb x (n+1)^2 + cheb x n^2 - 2*x*cheb x (n+1)*cheb x n = 1-x^2 := by
  induction n with
  | zero => simp [cheb]; ring
  | succ n ih =>
    change (2*x*cheb x (n+1)-cheb x n)^2 + cheb x (n+1)^2 -
      2*x*(2*x*cheb x (n+1)-cheb x n)*cheb x (n+1) = _
    linarith only [ih]

theorem cheb_interval (x : ℝ) (lo : -1 < x) (hi : x < 1) (n : ℕ) :
    |cheb x n| ≤ 1 := by
  have pos : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < 1+x by linarith)]
  have eqn : (cheb x (n+1) - x*cheb x n)^2 =
      (1-x^2)*(1-cheb x n^2) := by linarith only [energy x n]
  have nn : 0 ≤ 1-cheb x n^2 := nonneg_of_mul_nonneg_right (eqn ▸ sq_nonneg _) pos
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (cheb x n+1)], by nlinarith [sq_nonneg (cheb x n-1)]⟩

theorem cheb_at_clip {B : ℝ} (hb : B ≠ 0) (h : ℕ) :
    cheb (clip B) h = (B^h+(B⁻¹)^h)/2 := by
  induction h using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb,clip]
  | more h ih ih' =>
    rw [cheb,ih,ih']
    simp only [clip,pow_succ]
    field_simp
    ring

theorem cheb_clip_lower {B : ℝ} (hb : 0 < B) (h : ℕ) :
    B^h/2 ≤ cheb (clip B) h := by
  rw [cheb_at_clip hb.ne']
  have := pow_pos (inv_pos.mpr hb) h
  linarith

theorem clip_gt {B : ℝ} (hb : 1 < B) : 1 < clip B := by
  have bpos : 0 < B := by linarith
  have eqn : (clip B-1)*B = (B-1)^2/2 := by unfold clip; field_simp; ring
  by_contra! bad
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) bpos.le
  nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]

theorem peak_zero {B : ℝ} (hb : 0 < B) (m t h : ℕ) : peak m t h B 0 = 1 := by
  have positive : 0 < cheb (clip B) h := lt_of_lt_of_le (by positivity) (cheb_clip_lower hb h)
  simp [peak,roots_zero,positive.ne']

theorem roots_hit {w t : ℕ} (wp : 0 < w) (hwt : w ≤ t) : roots (w:ℝ) t = 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [roots]
    rcases eq_or_lt_of_le hwt with e|e
    · subst w
      have nonzero : (t:ℝ)+1 ≠ 0 := by positivity
      simp [Nat.cast_succ,nonzero]
    · simp [ih (by omega)]

theorem roots_large (u t : ℕ) (le : t ≤ u) :
    roots ((u:ℝ)+1) t = (-1:ℝ)^t*u.choose t := by
  induction t with
  | zero => simp [roots]
  | succ t ih =>
    rw [roots,ih (by omega),pow_succ]
    have pos : (t:ℝ)+1 ≠ 0 := by positivity
    have hnat := Nat.succ_mul_choose_eq u t
    rw [Nat.choose_succ_succ] at hnat
    have hr : ((u:ℝ)+1)*(u.choose t:ℝ) =
        ((u.choose t : ℝ)+(u.choose (t+1):ℝ))*((t:ℝ)+1) := by exact_mod_cast hnat
    have hc : ((u:ℝ)-t) * (u.choose t : ℝ) =
        (u.choose (t+1):ℝ)*((t:ℝ)+1) := by linarith only [hr]
    field_simp
    linear_combination -( (-1:ℝ)^t ) * hc

theorem peak_grid {m t h w : ℕ} {B : ℝ} (hb : 1 < B) (mp : 0 < m)
    (threshold : (clip B-1)*(m:ℝ) ≤ 2*t) (wp : 0 < w) (wm : w ≤ m) :
    |peak m t h B (w:ℝ)| ≤ 2*(m.choose t : ℝ)/B^h := by
  have bpos : 0 < B := by linarith
  have mpos : (0:ℝ) < m := by exact_mod_cast mp
  have bpow := pow_pos bpos h
  have den := cheb_clip_lower bpos h
  have dpos : 0 < cheb (clip B) h := by linarith
  by_cases hit : w ≤ t
  · rw [peak,roots_hit wp hit,zero_mul,zero_div,abs_zero]
    positivity
  · have wr : (t:ℝ) < w := by exact_mod_cast (show t<w by omega)
    have xmax : (w:ℝ) ≤ m := by exact_mod_cast wm
    have left : -1 < clip B - 2*(w:ℝ)/m := by
      have ww : 2*(w:ℝ)/m ≤ 2 := (div_le_iff₀ mpos).2 (by linarith)
      linarith [clip_gt hb]
    have right : clip B - 2*(w:ℝ)/m < 1 := by
      have ww : clip B-1 < 2*(w:ℝ)/m := (lt_div_iff₀ mpos).2 (by linarith)
      linarith
    have ch := cheb_interval _ left right h
    have roo : |roots (w:ℝ) t| ≤ m.choose t := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
      rw [Nat.cast_succ,roots_large u t (by omega),abs_mul,abs_pow]
      simpa using (show (u.choose t : ℝ) ≤ m.choose t by
        exact_mod_cast Nat.choose_le_choose t (show u≤m by omega))
    rw [peak,abs_div,abs_of_pos dpos,abs_mul,div_le_div_iff₀ dpos bpow]
    calc
      |roots (w:ℝ) t| * |cheb (clip B-2*(w:ℝ)/m) h| * B^h
          ≤ ((m.choose t:ℝ)*1)*B^h := by gcongr
      _ ≤ 2*(m.choose t:ℝ)*cheb (clip B) h := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m.choose t)) (sub_nonneg.mpr den)]

#print axioms cheb_interval
#print axioms peak_zero
#print axioms peak_grid
end C04Endpoint
end
