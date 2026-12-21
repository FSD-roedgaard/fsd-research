import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Finite laws, envelope duality and extremizers. The input to this
file is a classical flag probability and conditional binary score. The
quantum measurement reduction is a separate written proof.
-/
noncomputable section
namespace LabelChecks.Flag
open Finset

def tail (u x : ℝ) := max (x-u) 0

section Weights
variable {I : Type} [Fintype I] {w x : I → ℝ} {u M a e : ℝ} {h : ℝ → ℝ}

def avg (w x : I → ℝ) := ∑ i, w i * x i

theorem weighted_order (hpos : ∀ i, 0 ≤ w i)
    {f g : I → ℝ} (hle : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hpos i))

theorem null_upper (hpos : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (hnull : ∀ i, 0 ≤ x i ∧ x i ≤ u)
    (hcap : ∀ t, 0 ≤ t → t ≤ u → h t ≤ M) :
    avg w (fun i => h (x i)) ≤ M := by
  calc
    _ ≤ avg w (fun _ => M) :=
      weighted_order hpos (fun i => hcap _ (hnull i).1 (hnull i).2)
    _ = M := by rw [avg, ← sum_mul, hnorm, one_mul]

theorem alt_lower (hpos : ∀ i, 0 ≤ w i)
    (hinput : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hmajor : ∀ t, 0 ≤ t → t ≤ 1 → tail u t ≤ h t)
    (halt : e ≤ avg w (fun i => tail u (x i))) :
    e ≤ avg w (fun i => h (x i)) :=
  halt.trans (weighted_order hpos (fun i => hmajor _ (hinput i).1 (hinput i).2))

theorem matched_score_cap {J : Type} [Fintype J] {v y : J → ℝ}
    (hpos : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (hnull : ∀ i, 0 ≤ x i ∧ x i ≤ u)
    (hcap : ∀ t, 0 ≤ t → t ≤ u → h t ≤ M)
    (hpos' : ∀ j, 0 ≤ v j) (hinput : ∀ j, 0 ≤ y j ∧ y j ≤ 1)
    (hmajor : ∀ t, 0 ≤ t → t ≤ 1 → tail u t ≤ h t)
    (heq : avg v (fun j => h (y j)) = avg w (fun i => h (x i))) :
    avg v (fun j => tail u (y j)) ≤ M :=
  (alt_lower hpos' hinput hmajor le_rfl).trans
    (heq.le.trans (null_upper hpos hnorm hnull hcap))

theorem bounded_error_decision {z s r : ℝ}
    (hsep : 2*r < e-M) (hbound : |z-s| ≤ r) :
    (s ≤ M → z < (e+M)/2) ∧ (e ≤ s → (e+M)/2 < z) := by
  rw [abs_le] at hbound
  constructor <;> intro <;> linarith

/- f zeroes out inactive flags. For any competitor with weight v and
   success submass b ≤ u*v, the centered score is nonpositive there.
   The upper estimate is the TV inequality with the shifted effect f+u.
   It does not impose v=w. -/
def gain (u x : ℝ) : ℝ := if u < x then 1-u else 0
def loss (u x : ℝ) : ℝ := if u < x then -u else 0

theorem observed_tail (p t : ℝ) :
    gain u t * (p*t) + loss u t * (p*(1-t)) = p * tail u t := by
  by_cases ht : u < t
  · simp only [gain, loss, if_pos ht, tail, max_eq_left (sub_nonneg.mpr ht.le)]
    ring
  · simp [gain, loss, ht, tail, max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))]

theorem competitor_nonpositive {v b t : ℝ} (hb : b ≤ u*v) :
    gain u t * b + loss u t * (v-b) ≤ 0 := by
  by_cases ht : u < t
  · simp only [gain, loss, if_pos ht]
    linarith
  · simp [gain, loss, ht]

theorem one_flag_tv {p t v b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hb : b ≤ u*v) :
    2 * (p * tail u t) ≤ |p*t-b| + |p*(1-t)-(v-b)| + (1-2*u)*(p-v) := by
  have hh := competitor_nonpositive (t:=t) hb
  rw [← observed_tail]
  by_cases ht : u < t
  · simp only [gain, loss, if_pos ht] at hh ⊢
    linarith [le_abs_self (p*t-b), neg_le_abs (p*(1-t)-(v-b))]
  · simp only [gain, loss, if_neg ht, zero_mul, add_zero, mul_zero]
    have h1 := le_abs_self (p*t-b)
    have h2 := le_abs_self (p*(1-t)-(v-b))
    have h3 := neg_le_abs (p*t-b)
    have h4 := neg_le_abs (p*(1-t)-(v-b))
    rcases le_total p v with hp|hp
    · linarith [mul_nonneg hu (sub_nonneg.mpr hp)]
    · linarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hp)]

theorem free_weight_tv {v b : I → ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hb : ∀ i, b i ≤ u*v i) (hmass : ∑ i, w i = ∑ i, v i) :
    avg w (fun i => tail u (x i)) ≤
    (∑ i, (|w i*x i-b i| + |w i*(1-x i)-(v i-b i)|))/2 := by
  have hsum := sum_le_sum (s := (univ : Finset I))
    (fun i _ => one_flag_tv (p := w i) (t := x i) hu hu' (hb i))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, hmass, sub_self,
    mul_zero, add_zero] at hsum
  unfold avg
  linarith

theorem clipping_cost {p t : ℝ} (hp : 0 ≤ p) :
    (|p*t-p*min t u| + |p*(1-t)-p*(1-min t u)|)/2 = p * tail u t := by
  rcases le_total t u with ht | ht
  · simp [min_eq_left ht, tail, max_eq_right (sub_nonpos.mpr ht)]
  · rw [min_eq_right ht, tail, max_eq_left (sub_nonneg.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ht hp)),
      abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left ht 1) hp))]
    ring
end Weights

def linear (x : ℝ) := x / 4
def quadratic (x : ℝ) := (8*x-3)^2 / 100

theorem linear_null (x : ℝ) (_ : 0 ≤ x) (hx : x ≤ 3/4) :
    linear x ≤ 3/16 := by unfold linear; linarith

theorem linear_all (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    tail (3/4) x ≤ linear x := by
  unfold linear tail
  exact max_le (by linarith) (by linarith)

theorem quadratic_null (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3/4) :
    quadratic x ≤ 9/100 := by
  unfold quadratic
  linarith [mul_nonneg hx (sub_nonneg.mpr hx')]

theorem quadratic_all (x : ℝ) (_ : 0 ≤ x) (hx' : x ≤ 1) :
    tail (3/4) x ≤ quadratic x := by
  unfold quadratic tail
  apply max_le
  · linarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 21-16*x by linarith)]
  · linarith [sq_nonneg (8*x-3)]

/- Priors are presented as integration functionals. Each displayed
   convex combination is a probability law on [0,1]. -/
def yes₁ (f : ℝ → ℝ) := f (3/4)
def no₁ (f : ℝ → ℝ) := 3/4 * f 1 + 1/4 * f 0
def yes₂ (f : ℝ → ℝ) := 4/5 * f (3/4) + 1/5 * f 0
def no₂ (f : ℝ → ℝ) := 9/25 * f 1 + 16/25 * f (3/8)

theorem extremal_values :
    yes₁ (tail (3/4)) = 0 ∧ no₁ (tail (3/4)) = 3/16 ∧
    yes₂ (tail (3/4)) = 0 ∧ no₂ (tail (3/4)) = 9/100 := by
  norm_num [yes₁,no₁,yes₂,no₂,tail,max_def]

theorem affine_matching (a b : ℝ) :
    yes₁ (fun x => a*x+b) = no₁ (fun x => a*x+b) := by
  unfold yes₁ no₁
  ring

theorem quadratic_matching (a b c : ℝ) :
    yes₂ (fun x => a*x^2+b*x+c) = no₂ (fun x => a*x^2+b*x+c) := by
  unfold yes₂ no₂
  ring

theorem noisy_one_shot (a b : ℝ) :
    yes₁ (fun x => a*x+b) = no₁ (fun x => a*x+b) ∧
    yes₂ (fun x => a*x+b) = no₂ (fun x => a*x+b) := by
  exact ⟨affine_matching a b, by simpa using quadratic_matching 0 a b⟩

theorem noisy_two_shots (a b c d : ℝ) :
    yes₂ (fun x => (a*x+b)*(c*x+d)) = no₂ (fun x => (a*x+b)*(c*x+d)) := by
  unfold yes₂ no₂
  ring

end LabelChecks.Flag
#print axioms LabelChecks.Flag.weighted_order
#print axioms LabelChecks.Flag.null_upper
#print axioms LabelChecks.Flag.alt_lower
#print axioms LabelChecks.Flag.matched_score_cap
#print axioms LabelChecks.Flag.bounded_error_decision
#print axioms LabelChecks.Flag.observed_tail
#print axioms LabelChecks.Flag.competitor_nonpositive
#print axioms LabelChecks.Flag.one_flag_tv
#print axioms LabelChecks.Flag.free_weight_tv
#print axioms LabelChecks.Flag.clipping_cost
#print axioms LabelChecks.Flag.linear_null
#print axioms LabelChecks.Flag.linear_all
#print axioms LabelChecks.Flag.quadratic_null
#print axioms LabelChecks.Flag.quadratic_all
#print axioms LabelChecks.Flag.extremal_values
#print axioms LabelChecks.Flag.affine_matching
#print axioms LabelChecks.Flag.quadratic_matching
#print axioms LabelChecks.Flag.noisy_one_shot
#print axioms LabelChecks.Flag.noisy_two_shots
