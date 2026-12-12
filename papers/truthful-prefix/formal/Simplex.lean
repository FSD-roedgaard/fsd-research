/- Only the scalar inequality in the four-bit simplex example is checked. -/
import Mathlib.Algebra.Order.Field.Defs

namespace FSDV06.Simplex
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem cm (m n : ℕ) : (↑(m*n):R) = ↑m * ↑n := by
  induction n with
  | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, Nat.cast_add, ih, Nat.cast_succ, mul_add, mul_one]

private theorem cs (m : ℕ) : (↑m:R) < ↑(m+1) := by
  rw [Nat.cast_succ]
  exact lt_add_of_pos_right _ zero_lt_one

private theorem cle {m n : ℕ} (h : m ≤ n) : (↑m:R) ≤ ↑n := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih => exact ih.trans (cs n).le

private theorem clt {m n : ℕ} (h : m < n) : (↑m:R) < ↑n :=
  lt_of_lt_of_le (cs m) (cle (Nat.succ_le_of_lt h))

private theorem root_lower {x : R} {m k : ℕ} (hx : 0 ≤ x)
    (he : x*x = ↑m) (hk : k*k < (100*100)*m) :
    (↑k:R) < (↑(100:ℕ):R)*x := by
  have ht := clt (R:=R) hk
  rw [cm, cm, cm, ← he, ← mul_mul_mul_comm] at ht
  have hp : 0 ≤ (↑(100:ℕ):R) := Nat.cast_zero.ge.trans (cle (by decide : 0 ≤ 100))
  exact lt_of_not_ge (fun h => not_le_of_gt ht (mul_self_le_mul_self (mul_nonneg hp hx) h))

theorem prefix_gap {u v w : R} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eu : u*u = ↑(60:ℕ)) (ev : v*v = ↑(41:ℕ)) (ew : w*w = ↑(24:ℕ)) :
    (↑(19:ℕ):R) < u+v+w := by
  have h1 := root_lower (k:=774) hu eu (by decide)
  have h2 := root_lower (k:=640) hv ev (by decide)
  have h3 := root_lower (k:=489) hw ew (by decide)
  have h := add_lt_add (add_lt_add h1 h2) h3
  rw [← Nat.cast_add, ← Nat.cast_add, ← mul_add, ← mul_add] at h
  have k := clt (R:=R) (by decide : 100*19 < 774+640+489)
  rw [cm] at k
  have hp : 0 ≤ (↑(100:ℕ):R) := Nat.cast_zero.ge.trans (cle (by decide : 0 ≤ 100))
  exact lt_of_mul_lt_mul_left (lt_trans k h) hp

#print axioms prefix_gap
end FSDV06.Simplex
