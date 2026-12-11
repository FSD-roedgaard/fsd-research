import SharpCoefficient
import RobustCertificate

namespace BinaryRecognition
open Finset Verification
open scoped BigOperators
noncomputable section
variable {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]

def questionLoss (q : I → L → Bool) (i : I) (a : Bool) (l : L) (_ : Unit) : ℝ :=
  if q i l = a then 0 else 1

theorem binary_subset_cost (w : I → ℝ) (q : I → L → Bool) (S : Finset L)
    (s : L → Unit) : subsetCost w (questionLoss q) S s = mean w (fun i => (minority S (q i) : ℝ)) := by
  classical
  unfold subsetCost mean
  apply sum_congr rfl; intro i _
  congr 1
  let v (a : Bool) := ∑ l ∈ S, questionLoss q i a l (s l)
  have hf : v false = positives S (q i) := by
    have e (l : L) : questionLoss q i false l (s l) =
        (if q i l = true then (1:ℝ) else 0) := by cases h : q i l <;> simp [questionLoss,h]
    simp only [v, e, sum_boole, positives]
  have ht : v true = (S.card : ℝ) - positives S (q i) := by
    have e (l : L) : questionLoss q i true l (s l) =
        1-(if q i l = true then (1:ℝ) else 0) := by cases h : q i l <;> simp [questionLoss,h]
    simp [v,e,sum_sub_distrib,sum_boole,positives]
  have hmin : minimumValue v = min (v false) (v true) := by
    apply le_antisymm
    · exact le_min (minimumValue_le _ _) (minimumValue_le _ _)
    · change _ ≤ v (minimumAt v)
      cases h : minimumAt v
      · exact min_le_left _ _
      · exact min_le_right _ _
  change minimumValue v = _
  rw [hmin,hf,ht]
  simp [minority, Nat.cast_min, Nat.cast_sub (positives_le S (q i))]

theorem bayes_iff_lists (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (q : I → L → Bool)
    (C : ℝ) (hC : 0 ≤ C) :
    (∀ (p : L → Unit → ℝ), (∀ l x, 0 ≤ p l x) → targetRisk p ≤ C * auditRisk w (questionLoss q) p) ↔
    (∀ S : Finset L, 2 ≤ S.card →
       (S.card : ℝ)-1 ≤ C * mean w (fun i => (minority S (q i) : ℝ))) := by
  rw [← sharp_coefficient w (questionLoss q) C hC hw]
  constructor
  · intro h S _
    simpa only [binary_subset_cost] using h S (fun _ => ())
  · intro h S s
    rw [binary_subset_cost]
    by_cases hk : 2 ≤ S.card
    · exact h S hk
    · have hr : (S.card : ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
      have hn : 0 ≤ mean w (fun i => (minority S (q i) : ℝ)) :=
        sum_nonneg (fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
      linarith [mul_nonneg hC hn]

theorem robust_bayes_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (δ e4 e6 B : ℝ) (hd : 0 ≤ δ) (hgood : 0 < 3-4*B)
    (hB : 2*δ ≤ B) (hB4 : 2*δ + 4*e4/3 ≤ B) (hB6 : δ + 4*e6/15 ≤ B)
    (pair : ∀ a b, a ≠ b → 1 - 2*r * mean w (fun i => unequal (q i a) (q i b)) ≤ δ)
    (h4 : ∀ S : Finset L, S.card=4 → 1/16-e4 ≤ mean (augWeight r w) (fun i => four (amplitude S (augQuestion q i))))
    (h6 : ∀ S : Finset L, S.card=6 → 1/16-e6 ≤ mean (augWeight r w) (fun i => six (amplitude S (augQuestion q i))))
    (p : L → Unit → ℝ) (hp : ∀ l x, 0 ≤ p l x) :
    targetRisk p ≤ (8*r/(3-4*B)) * auditRisk w (questionLoss q) p := by
  have hc : 0 ≤ 8*r/(3-4*B) := div_nonneg (mul_nonneg (by norm_num) hr0) hgood.le
  apply (bayes_iff_lists w hw q _ hc).mpr _ p hp
  intro S hk
  rw [div_mul_eq_mul_div, le_div_iff₀ hgood, mul_comm]
  exact robust_subset_certificate r hr0 hr1 w hw ht q δ e4 e6 B hd hB hB4 hB6 pair h4 h6 S hk

theorem exact_bayes_given_pairs (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (hp : ∀ a b, a ≠ b → 2*r * mean w (fun i => unequal (q i a) (q i b)) = 1) :
    (∀ (p : L → Unit → ℝ), (∀ l x, 0 ≤ p l x) →
        targetRisk p ≤ (8*r/3)*auditRisk w (questionLoss q) p) ↔
    (∀ S : Finset L, 2 ≤ S.card →
      (S.card = 4 → 1 ≤ 16 * mean (augWeight r w) (fun i => four (amplitude S (augQuestion q i)))) ∧
      (S.card = 6 → 1 ≤ 16 * mean (augWeight r w) (fun i => six (amplitude S (augQuestion q i))))) := by
  rw [← recognition_given_pairs r hr0 hr1 w hw ht q hp, bayes_iff_lists w hw q]
  · constructor <;> intro h S hk <;> specialize h S hk <;> linarith
  · exact div_nonneg (mul_nonneg (by norm_num) hr0) (by norm_num)
#print axioms binary_subset_cost
#print axioms robust_bayes_bound
#print axioms exact_bayes_given_pairs
end
end BinaryRecognition
