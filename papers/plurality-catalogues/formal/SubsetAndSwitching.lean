import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace SignSwitching
open Finset
open scoped BigOperators
variable {α γ : Type*}

theorem cheapSubset (s : Finset α) (r : ℕ) (w : α → ℝ) (hr : r ≤ s.card) :
    ∃ u ⊆ s, u.card = r ∧
      (s.card : ℝ) * (∑ x ∈ u, w x) ≤ (r : ℝ) * ∑ x ∈ s, w x := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases heq : r = s.card
  · exact ⟨s, Subset.rfl, heq.symm, by rw [heq]⟩
  · have hlt : r < s.card := by omega
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image w (Finset.card_pos.mp (by omega))
    have hc : (s.erase a).card + 1 = s.card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨u, hus, huc, hcost⟩ := ih (s.erase a) (Finset.erase_ssubset ha) (by omega)
    have hsub : u ⊆ s := fun x hx => Finset.mem_of_mem_erase (hus hx)
    refine ⟨u, hsub, huc, ?_⟩
    have hull : (∑ x ∈ u, w x) ≤ (r : ℝ) * w a := by
      calc
        _ ≤ ∑ _x ∈ u, w a := Finset.sum_le_sum (fun i hi => hmax i (hsub hi))
        _ = _ := by simp [huc]
    have hcr : ((s.erase a).card : ℝ) + 1 = s.card := by exact_mod_cast hc
    have hs : (∑ x ∈ s.erase a, w x) + w a = ∑ x ∈ s, w x :=
      Finset.sum_erase_add _ _ ha
    rw [← hcr, ← hs, add_mul, mul_add, one_mul]
    exact add_le_add hcost hull

/-- This theorem simultaneously handles the majority cost of every list and
all choices of positive coordinate weights. The center hypotheses give the
exact minimized sum of the item costs, also if centers can tie. -/
theorem costTruncation (D : Finset α → ℝ) (d : α → γ → ℝ)
    (achieves : ∀ s, ∃ y, D s = ∑ x ∈ s, d x y)
    (minimum : ∀ s y, D s ≤ ∑ x ∈ s, d x y)
    (s : Finset α) (r : ℕ) (hr : r ≤ s.card) :
    ∃ u ⊆ s, u.card = r ∧ (s.card : ℝ) * D u ≤ (r : ℝ) * D s := by
  obtain ⟨y, hy⟩ := achieves s
  obtain ⟨u, hus, hc, hw⟩ := cheapSubset s r (fun x => d x y) hr
  refine ⟨u, hus, hc, ?_⟩
  rw [hy]
  exact (mul_le_mul_of_nonneg_left (minimum u y) (Nat.cast_nonneg _)).trans hw

/-- Sharp finite-n truncation certificate, in a division-free formulation.
With a nonnegative additive minimized cost D and any hereditary family of
admissible lists, a local multiplier C on sizes through r yields the global
multiplier r(n−1)C/[n(r−1)]. -/
theorem truncationMultiplier (D : Finset α → ℝ) (d : α → γ → ℝ)
    (achieves : ∀ s, ∃ y, D s = ∑ x ∈ s, d x y)
    (minimum : ∀ s y, D s ≤ ∑ x ∈ s, d x y)
    (valid : Finset α → Prop) (down : ∀ s u, valid s → u ⊆ s → valid u)
    (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (tested : ∀ u, valid u → 2 ≤ u.card → u.card ≤ r → (u.card : ℝ)-1 ≤ C*D u)
    (s : Finset α) (hs : valid s) (hsk : 2 ≤ s.card) (hk : s.card ≤ n) :
    (n : ℝ) * ((r : ℝ)-1) * ((s.card : ℝ)-1) ≤ (r : ℝ) * ((n : ℝ)-1) * (C*D s) := by
  have hnr : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hkn : (s.card : ℝ) ≤ n := by exact_mod_cast hk
  have hk2 : (2 : ℝ) ≤ s.card := by exact_mod_cast hsk
  by_cases hsmall : s.card ≤ r
  · have hloc := tested s hs hsk hsmall
    have hcpos : 0 ≤ C*D s := by linarith
    calc
      _ ≤ (n : ℝ)*((r : ℝ)-1)*(C*D s) :=
        mul_le_mul_of_nonneg_left hloc (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hcpos
  · have hlarge : r ≤ s.card := by omega
    obtain ⟨u, hus, hu, hcost⟩ := costTruncation D d achieves minimum s r hlarge
    have hloc := tested u (down s u hs hus) (hu ▸ hr) (le_of_eq hu)
    rw [hu] at hloc
    have hbase : (s.card : ℝ)*((r : ℝ)-1) ≤ (r : ℝ)*(C*D s) := by
      calc
        _ ≤ (s.card : ℝ)*(C*D u) := mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg _)
        _ = C*((s.card : ℝ)*D u) := by ring
        _ ≤ C*((r : ℝ)*D s) := mul_le_mul_of_nonneg_left hcost hC
        _ = _ := by ring
    have hfactor : (n : ℝ)*((s.card : ℝ)-1) ≤ ((n : ℝ)-1)*s.card := by linarith
    calc
      _ = ((n : ℝ)*((s.card : ℝ)-1))*((r : ℝ)-1) := by ring
      _ ≤ (((n : ℝ)-1)*s.card)*((r : ℝ)-1) :=
        mul_le_mul_of_nonneg_right hfactor (by linarith)
      _ = ((n : ℝ)-1)*((s.card : ℝ)*((r : ℝ)-1)) := by ring
      _ ≤ ((n : ℝ)-1)*((r : ℝ)*(C*D s)) :=
        mul_le_mul_of_nonneg_left hbase (by linarith)
      _ = _ := by ring

/-- The optimum over antipodal row copies for a fixed switching vector. -/
theorem switchingSubset [DecidableEq α] (allRows : Finset α) (w : α → ℝ) (K : ℝ) :
    (∃ p ⊆ allRows, ∃ n ⊆ allRows, K ≤ (∑ i ∈ p, w i) - ∑ i ∈ n, w i) ↔
      K ≤ ∑ i ∈ allRows, |w i| := by
  classical
  constructor
  · rintro ⟨p, hp, n, hn, h⟩
    have hp' : (∑ i ∈ p, w i) ≤ ∑ i ∈ allRows, max (w i) 0 := by
      exact (Finset.sum_le_sum (fun i _ => le_max_left _ _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => le_max_right _ _))
    have hn' : (∑ i ∈ n, -(w i)) ≤ ∑ i ∈ allRows, max (-(w i)) 0 := by
      exact (Finset.sum_le_sum (fun i _ => le_max_left _ _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => le_max_right _ _))
    have hid (v : ℝ) : max v 0 + max (-v) 0 = |v| := by
      rcases le_total 0 v with hv|hv
      · simp [max_eq_left hv, max_eq_right (neg_nonpos.mpr hv), abs_of_nonneg hv]
      · simp [max_eq_right hv, max_eq_left (neg_nonneg.mpr hv), abs_of_nonpos hv]
    have hsum := add_le_add hp' hn'
    rw [← Finset.sum_add_distrib] at hsum
    simp only [hid, Finset.sum_neg_distrib] at hsum
    linarith
  · intro h
    let p := allRows.filter (fun i => 0 ≤ w i)
    let n := allRows.filter (fun i => ¬ 0 ≤ w i)
    refine ⟨p, Finset.filter_subset _ _, n, Finset.filter_subset _ _, ?_⟩
    have hid : (∑ i ∈ p, w i) - ∑ i ∈ n, w i = ∑ i ∈ allRows, |w i| := by
      rw [show p = _ from rfl, show n = _ from rfl, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hp : 0 ≤ w i
      · simp [hp, abs_of_nonneg hp]
      · simp [hp, abs_of_nonpos (le_of_not_ge hp)]
    rwa [hid]

theorem singletonThresholdAlgebra (m K k D : ℝ) :
    2 * D + (K - m) * k ≤ K * (k - 1) ↔ K ≤ m * k - 2 * D := by
  constructor <;> intro h <;> nlinarith

#print axioms cheapSubset
#print axioms costTruncation
#print axioms truncationMultiplier
#print axioms switchingSubset
#print axioms singletonThresholdAlgebra
end SignSwitching
