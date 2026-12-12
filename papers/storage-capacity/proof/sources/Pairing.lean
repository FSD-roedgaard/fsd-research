import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An algebraic reduction of the sharp four-sign moment to two scalar chords.
    The functions used later are P(t)=t^r and W(t)=t^(2-r). -/
namespace C06Local
noncomputable section

def two (P : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (P ((x+y)^2) + P ((x-y)^2))/2

def eight (P : ℝ → ℝ) (x y z w : ℝ) : ℝ :=
  (P ((x+y+z+w)^2) + P ((x+y+z-w)^2) +
   P ((x+y-z+w)^2) + P ((x+y-z-w)^2) +
   P ((x-y+z+w)^2) + P ((x-y+z-w)^2) +
   P ((x-y-z+w)^2) + P ((x-y-z-w)^2))/8

structure Chords (P W : ℝ → ℝ) (h : ℝ) : Prop where
  one : 1 ≤ h
  pos : ∀ u, 0 < u → 0 < W u
  zero : 0 ≤ W 0
  concave : ∀ s : ℝ, 0 ≤ 1+s → 0 ≤ 1-s → W (1+s)+W (1-s) ≤ 2
  chord : ∀ s : ℝ, 0 ≤ 1+s → 0 ≤ 1-s →
    (P (1+s)+P (1-s))/2 ≤ 1+(h-1)*s^2
  scaled : ∀ a b : ℝ, two P a b ≤
    h * P (a^2+b^2) - (h-1) * ((a^2-b^2)^2 / W (a^2+b^2))

variable {P W : ℝ → ℝ} {h : ℝ}

/-- Weighted square completion, including a vanishing denominator. -/
theorem Chords.square (H : Chords P W h) (a b q : ℝ) :
    2*q*(a^2-b^2) - q^2*W (a^2+b^2) ≤ (a^2-b^2)^2 / W (a^2+b^2) := by
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with hz|hz
  · have he : a^2-b^2=0 := by linarith [sq_nonneg a, sq_nonneg b]
    rw [he, ←hz]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    linarith [mul_nonneg (sq_nonneg q) H.zero]
  · apply (le_div_iff₀ (H.pos _ hz)).2
    linarith only [sq_nonneg (a^2-b^2-q*W (a^2+b^2))]

/-- Pair a choice of two auxiliary signs with its global opposite. -/
theorem Chords.opposite (H : Chords P W h) (a b c d s q : ℝ)
    (hu : a^2+b^2 = 1+s) (hv : c^2+d^2 = 1-s)
    (hq : (a^2-b^2) - (c^2-d^2) = 2*q) :
    (two P a b + two P c d)/2 ≤ h+h*(h-1)*s^2-(h-1)*q^2 := by
  have up : 0 ≤ 1+s := hu ▸ add_nonneg (sq_nonneg a) (sq_nonneg b)
  have um : 0 ≤ 1-s := hv ▸ add_nonneg (sq_nonneg c) (sq_nonneg d)
  have e := H.square a b q
  have f := H.square c d (-q)
  have k := H.concave s up um
  rw [←hu, ←hv] at k
  have v : 2*q^2 ≤ (a^2-b^2)^2/W (a^2+b^2) + (c^2-d^2)^2/W (c^2+d^2) := by
    linarith only [e,f, mul_le_mul_of_nonneg_left k (sq_nonneg q),
      congrArg (fun x : ℝ => 2*q*x) hq]
  have g := H.chord s up um
  rw [←hu, ←hv] at g
  have hp := H.one
  linarith only [H.scaled a b, H.scaled c d, mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ h),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hp)]

theorem Chords.pairing (H : Chords P W h) (x y z w : ℝ)
    (hn : x^2+y^2+z^2+w^2=1) :
    eight P x y z w ≤ h + (h-1)^2*((2*x*y)^2+(2*z*w)^2) := by
  have e := H.opposite (x+y) (z+w) (x-y) (z-w) (2*x*y+2*z*w) (2*x*y-2*z*w)
    (by linarith only [hn]) (by linarith only [hn]) (by ring)
  have f := H.opposite (x+y) (z-w) (x-y) (z+w) (2*x*y-2*z*w) (2*x*y+2*z*w)
    (by linarith only [hn]) (by linarith only [hn]) (by ring)
  have t : eight P x y z w =
      ((two P (x+y) (z+w) + two P (x-y) (z-w))/2 +
       (two P (x+y) (z-w) + two P (x-y) (z+w))/2)/2 := by
    unfold eight two
    ring_nf
  rw [t]
  linarith only [e,f]

/-- All three pair partitions remove the dependence on the ordering of the inputs. -/
theorem Chords.four (H : Chords P W h) (x y z w : ℝ)
    (hn : x^2+y^2+z^2+w^2=1) :
    eight P x y z w ≤ (1+h^2)/2 := by
  have e := H.pairing x y z w hn
  have f := H.pairing x z y w (by linarith only [hn])
  have g := H.pairing x w y z (by linarith only [hn])
  rw [show eight P x z y w = eight P x y z w by unfold eight; ring_nf] at f
  rw [show eight P x w y z = eight P x y z w by unfold eight; ring_nf] at g
  have t : ((2*x*y)^2+(2*z*w)^2) + ((2*x*z)^2+(2*y*w)^2)
        + ((2*x*w)^2+(2*y*z)^2) ≤ 3/2 := by
    have h2 : (x^2+y^2+z^2+w^2)^2 = 1 := by rw [hn]; norm_num
    linarith only [h2, sq_nonneg (x^2-y^2), sq_nonneg (x^2-z^2), sq_nonneg (x^2-w^2),
      sq_nonneg (y^2-z^2), sq_nonneg (y^2-w^2), sq_nonneg (z^2-w^2)]
  linarith only [e,f,g,mul_le_mul_of_nonneg_left t (sq_nonneg (h-1))]

#print axioms Chords.square
#print axioms Chords.opposite
#print axioms Chords.four
end
end C06Local
