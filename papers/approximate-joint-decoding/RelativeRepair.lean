import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace JointReadout.Repair

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def act (T : I → E →ₗᵢ[ℝ] E) (v : E) : List I → E
  | [] => v
  | i :: w => T i (act T v w)

theorem wordTelescoping (T : I → E →ₗᵢ[ℝ] E) (v : E) (w : List I) :
    ‖act T v w - v‖ ≤ (w.map (fun i => ‖T i v-v‖)).sum := by
  induction w with
  | nil => simp [act]
  | cons i w ih =>
    simp only [act, List.map_cons, List.sum_cons]
    calc
      ‖T i (act T v w)-v‖ ≤ ‖T i (act T v w)-T i v‖ + ‖T i v-v‖ := by simpa only [dist_eq_norm] using dist_triangle (T i (act T v w)) (T i v) v
      _ = ‖act T v w-v‖ + ‖T i v-v‖ := by rw [←map_sub, (T i).norm_map]
      _ ≤ _ := by linarith

theorem wordSquareControl (T : I → E →ₗᵢ[ℝ] E) (v : E) (w : List I)
    (b : ℝ) (h : ∀ i, ‖T i v-v‖ ≤ 2*b) :
    ‖act T v w-v‖^2 ≤ 4*(w.length:ℝ)^2 * b^2 := by
  have hh : (w.map (fun i => ‖T i v-v‖)).sum ≤ (w.length:ℝ)*(2*b) := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith [h i]
  have ha := (wordTelescoping T v w).trans hh
  calc
    _ ≤ ((w.length:ℝ)*(2*b))^2 := by exact pow_le_pow_left₀ (norm_nonneg _) ha _
    _ = _ := by ring

theorem inverseRootLipschitz {t : ℝ} (ht : 1/2 ≤ t) :
    |(Real.sqrt t)⁻¹ - 1| ≤ |t-1| := by
  let u := Real.sqrt t
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have h2 : u^2=t := Real.sq_sqrt (by linarith)
  have hu' : 1/2 < u := by nlinarith
  have hd : 1 ≤ u*(1+u) := by nlinarith
  have hid : ((u)⁻¹-1)*(u*(1+u))=1-t := by
    field_simp [ne_of_gt (show 0<u by linarith)]
    nlinarith
  change |u⁻¹-1| ≤ |t-1|
  rw [←abs_neg (t-1), neg_sub, ←hid, abs_mul, abs_of_nonneg (by linarith : 0≤u*(1+u))]
  nlinarith [abs_nonneg (u⁻¹-1)]

theorem repairedSquare {c d s : ℝ} (h : 0≤c+d) (hcd : c+d≤9/4) (hs : 0≤s) :
    (Real.sqrt (c+d)+(3/2)*s)^2 ≤ c+d+5*s+3*s^2 := by
  have hsq := Real.sq_sqrt h
  have hp := Real.sqrt_nonneg (c+d)
  have hle : Real.sqrt (c+d) ≤ 3/2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hle hs, sq_nonneg s]

#print axioms wordTelescoping
#print axioms wordSquareControl
#print axioms inverseRootLipschitz
#print axioms repairedSquare
end JointReadout.Repair
