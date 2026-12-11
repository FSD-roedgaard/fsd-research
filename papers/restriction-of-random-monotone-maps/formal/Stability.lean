import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The half-L1 distance to a distribution supported at two endpoints has
three terms: interior mass, difference at the full endpoint, and difference
at the empty endpoint. The manuscript identifies these algebraic inputs with
masses of ideals under the stated observational restrictions. -/

namespace EndpointStability

/-- Here a is full mass and 1−b is empty mass. The intervening mass is b−a. -/
noncomputable def endpointTV (a b p : ℝ) : ℝ := (b - a + |p - a| + |b - p|) / 2

theorem endpointTV_eq_max {a b : ℝ} (hab : a ≤ b) (p : ℝ) :
    endpointTV a b p = max (b-a) (max (b-p) (p-a)) := by
  unfold endpointTV
  rcases le_total p a with h | h
  · rw [abs_of_nonpos (by linarith : p-a ≤ 0), abs_of_nonneg (by linarith : 0 ≤ b-p),
        max_eq_left (by linarith : p-a ≤ b-p), max_eq_right (by linarith : b-a ≤ b-p)]
    ring
  · rcases le_total p b with h' | h'
    · rw [abs_of_nonneg (by linarith : 0 ≤ p-a), abs_of_nonneg (by linarith : 0 ≤ b-p)]
      rw [max_eq_left (max_le (by linarith) (by linarith) : max (b-p) (p-a) ≤ b-a)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ p-a), abs_of_nonpos (by linarith : b-p ≤ 0),
          max_eq_right (by linarith : b-p ≤ p-a), max_eq_right (by linarith : b-a ≤ p-a)]
      ring

theorem endpointTV_le_iff {a b p d : ℝ} (hab : a ≤ b) :
    endpointTV a b p ≤ d ↔ b-a ≤ d ∧ b-d ≤ p ∧ p ≤ a+d := by
  rw [endpointTV_eq_max hab, max_le_iff, max_le_iff]
  constructor
  · rintro ⟨hm, hb, ha⟩
    exact ⟨hm, by linarith, by linarith⟩
  · rintro ⟨hm, hb, ha⟩
    exact ⟨hm, by linarith, by linarith⟩

/-- A single parameter within the target error follows from the copy and
two-block comparisons for every member of the family. -/
theorem stable_parameter {I : Type*} [Nonempty I] (a b : I → ℝ) {d : ℝ}
    (hd : 0 ≤ d) (boundsA : ∀ i, 0 ≤ a i) (ordered : ∀ i, a i ≤ b i)
    (boundsB : ∀ i, b i ≤ 1) (copyEstimate : ∀ i, b i - a i ≤ d)
    (twoBlockEstimate : ∀ i j, b i ≤ a j + 2*d) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ i, endpointTV (a i) (b i) p ≤ d := by
  let i₀ : I := Classical.choice inferInstance
  have nonemptyB : (Set.range b).Nonempty := ⟨b i₀, i₀, rfl⟩
  have sup_le {c : ℝ} (h : ∀ i, b i ≤ c) : sSup (Set.range b) ≤ c := by
    apply csSup_le nonemptyB
    rintro _ ⟨i, rfl⟩
    exact h i
  have boundedB : BddAbove (Set.range b) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact boundsB i
  refine ⟨max 0 (sSup (Set.range b) - d), le_max_left _ _, ?_, ?_⟩
  · exact max_le zero_le_one (by linarith [sup_le boundsB])
  · intro i
    apply (endpointTV_le_iff (ordered i)).mpr
    refine ⟨copyEstimate i, ?_, ?_⟩
    · have hb : b i ≤ sSup (Set.range b) := le_csSup boundedB ⟨i, rfl⟩
      exact (sub_le_sub_right hb d).trans (le_max_right _ _)
    · have hcross := sup_le (fun j => twoBlockEstimate j i)
      exact max_le (by linarith [boundsA i]) (by linarith)

/-- If a first event forces a second, the two restriction discrepancies imply
the two-block estimate. Input r and s are observed event masses in the common
ambient law. -/
theorem two_block_bound {b a r s d : ℝ} (hbr : |b-r| ≤ d) (hrs : r ≤ s)
    (hsa : |s-a| ≤ d) : b ≤ a + 2*d := by
  have h₁ := (abs_le.mp hbr).2
  have h₂ := (abs_le.mp hsa).2
  linarith

#print axioms endpointTV_eq_max
#print axioms endpointTV_le_iff
#print axioms two_block_bound
#print axioms stable_parameter

end EndpointStability
