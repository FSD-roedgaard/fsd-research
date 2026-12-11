import Recognition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

namespace BinaryRecognition
open Finset
open scoped BigOperators
noncomputable section
variable {I L : Type*} [Fintype I]
def sign (b : Bool) : ℝ := if b then 1 else -1
def unequal (b c : Bool) : ℝ := if b = c then 0 else 1
def positives (S : Finset L) (f : L → Bool) : ℕ := (S.filter (fun l => f l = true)).card
def magnitude (k c : ℕ) : ℕ := if k ≤ 2*c then 2*c-k else k-2*c
def minority (S : Finset L) (f : L → Bool) : ℕ := min (positives S f) (S.card - positives S f)
def amplitude (S : Finset L) (f : L → Bool) : ℕ := magnitude S.card (positives S f)

theorem positives_le (S : Finset L) (f : L → Bool) : positives S f ≤ S.card :=
  S.card_filter_le _
theorem amplitude_properties (S : Finset L) (f : L → Bool) :
    amplitude S f ≤ S.card ∧ amplitude S f % 2 = S.card % 2 ∧
    amplitude S f + 2 * minority S f = S.card := by
  have hh := positives_le S f
  simp only [amplitude, magnitude, minority]
  split <;> omega

theorem square_amplitude (S : Finset L) (f : L → Bool) :
    (amplitude S f : ℝ)^2 = (∑ l ∈ S, sign (f l))^2 := by
  have sumsign : (∑ l ∈ S, sign (f l)) = 2*(positives S f : ℝ) - S.card := by
    have point (l : L) : sign (f l) = 2*(if f l = true then 1 else 0) - 1 := by
      cases h : f l <;> norm_num [sign]
    simp_rw [point]
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp [positives]
  rw [sumsign]
  unfold amplitude magnitude
  split
  next h => simp [Nat.cast_sub h]
  next h => rw [Nat.cast_sub (le_of_not_ge h)]; push_cast; ring

theorem mean_sign_product (w : I → ℝ) (ht : ∑ i, w i = 1) (f g : I → Bool) :
    mean w (fun i => sign (f i) * sign (g i)) =
      1 - 2 * mean w (fun i => unequal (f i) (g i)) := by
  have point (i : I) : sign (f i) * sign (g i) = 1 + (-2) * unequal (f i) (g i) := by
    cases h : f i <;> cases hg : g i <;> norm_num [sign, unequal]
  have h := congrArg (mean w) (funext point)
  simp only [plus, constant _ ht, scalar] at h
  linarith

theorem mean_finite_sum (w : I → ℝ) (S : Finset L) (f : L → I → ℝ) :
    mean w (fun i => ∑ l ∈ S, f l i) = ∑ l ∈ S, mean w (f l) := by
  simp only [mean, mul_sum]
  exact sum_comm

theorem second_moment (w : I → ℝ) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (hp : ∀ a b, a ≠ b → 2 * mean w (fun i => unequal (q i a) (q i b)) = 1)
    (S : Finset L) : mean w (fun i => (amplitude S (q i) : ℝ)^2) = S.card := by
  classical
  have hgram (a b : L) :
      mean w (fun i => sign (q i a) * sign (q i b)) = if a = b then 1 else 0 := by
    rw [mean_sign_product _ ht]
    by_cases h : a = b
    · subst b; simp [unequal, mean]
    · simp only [h, if_false, hp a b h]; norm_num
  have expand (i : I) : (amplitude S (q i) : ℝ)^2 =
      ∑ a ∈ S, ∑ b ∈ S, sign (q i a) * sign (q i b) := by
    rw [square_amplitude, pow_two, sum_mul]
    simp [mul_sum]
  calc
    _ = mean w (fun i => ∑ a ∈ S, ∑ b ∈ S, sign (q i a) * sign (q i b)) :=
      congrArg (mean w) (funext expand)
    _ = ∑ a ∈ S, ∑ b ∈ S, mean w (fun i => sign (q i a) * sign (q i b)) := by
      rw [mean_finite_sum]
      apply sum_congr rfl; intro a ha; exact mean_finite_sum _ _ _
    _ = _ := by simp_rw [hgram]; simp

def augWeight (r : ℝ) (w : I → ℝ) : Option I → ℝ
  | none => 1 - r
  | some i => r * w i
def augQuestion (q : I → L → Bool) : Option I → L → Bool
  | none => fun _ => false
  | some i => q i

theorem augTotal (r : ℝ) (w : I → ℝ) (ht : ∑ i, w i = 1) :
    ∑ i, augWeight r w i = 1 := by
  rw [Fintype.sum_option]
  simp [augWeight, ← mul_sum, ht]
theorem augMean (r : ℝ) (w : I → ℝ) (f : Option I → ℝ) :
    mean (augWeight r w) f = (1-r)*f none + r * mean w (fun i => f (some i)) := by
  simp only [mean, Fintype.sum_option, augWeight, mul_sum, mul_assoc]

/-- Given the extremal pair separations, this is the full all-subset
inequality iff the four/six tests, for a concrete finite catalogue. The
constant r is the original question mass in the augmented experiment. -/
theorem recognition_given_pairs (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (hp : ∀ a b, a ≠ b → 2*r * mean w (fun i => unequal (q i a) (q i b)) = 1) :
    (∀ S : Finset L, 2 ≤ S.card →
      3 * ((S.card : ℝ)-1) ≤ 8*r * mean w (fun i => (minority S (q i) : ℝ))) ↔
    (∀ S : Finset L, 2 ≤ S.card →
      (S.card = 4 → 1 ≤ 16 * mean (augWeight r w) (fun i => four (amplitude S (augQuestion q i)))) ∧
      (S.card = 6 → 1 ≤ 16 * mean (augWeight r w) (fun i => six (amplitude S (augQuestion q i))))) := by
  have total := augTotal r w ht
  have nonneg (i : Option I) : 0 ≤ augWeight r w i := by
    cases i with
    | none => exact sub_nonneg.mpr hr1
    | some i => exact mul_nonneg hr0 (hw i)
  have pair (a b : L) (h : a ≠ b) :
      2 * mean (augWeight r w) (fun i => unequal (augQuestion q i a) (augQuestion q i b)) = 1 := by
    rw [augMean]
    simpa [augQuestion, unequal, mul_assoc] using hp a b h
  have localEquiv (S : Finset L) (hk : 2 ≤ S.card) :
      (3 * ((S.card : ℝ)-1) ≤ 8*r * mean w (fun i => (minority S (q i) : ℝ))) ↔
      ((S.card = 4 → 1 ≤ 16 * mean (augWeight r w) (fun i => four (amplitude S (augQuestion q i)))) ∧
      (S.card = 6 → 1 ≤ 16 * mean (augWeight r w) (fun i => six (amplitude S (augQuestion q i))))) := by
    rw [← localMomentIff nonneg total S.card hk (fun i => amplitude S (augQuestion q i))
      (fun i => (amplitude_properties _ _).1) (fun i => (amplitude_properties _ _).2.1)
      (second_moment _ total _ pair S)]
    have point (i : Option I) :
        (amplitude S (augQuestion q i) : ℝ) + 2 * (minority S (augQuestion q i) : ℝ) = S.card := by
      exact_mod_cast (amplitude_properties S (augQuestion q i)).2.2
    have he := congrArg (mean (augWeight r w)) (funext point)
    simp only [plus, scalar, constant _ total] at he
    have augMin : mean (augWeight r w) (fun i => (minority S (augQuestion q i) : ℝ)) =
        r * mean w (fun i => (minority S (q i) : ℝ)) := by
      rw [augMean]
      simp [augQuestion, minority, positives]
    rw [augMin] at he
    constructor <;> intro h <;> linarith
  constructor
  · intro h S hk; exact (localEquiv S hk).mp (h S hk)
  · intro h S hk; exact (localEquiv S hk).mpr (h S hk)

#print axioms second_moment
#print axioms recognition_given_pairs
end
end BinaryRecognition
