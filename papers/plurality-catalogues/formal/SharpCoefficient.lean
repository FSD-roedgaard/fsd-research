import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace Verification
open Finset
open scoped BigOperators
noncomputable section
variable {L : Type*} [Fintype L] [Nonempty L]
variable {E : L → Type*} [∀ l, Fintype (E l)] [∀ l, Nonempty (E l)]

def maximumAt {A : Type*} [Nonempty A] [Fintype A] (f : A → ℝ) : A :=
  Classical.choose (univ.exists_max_image f univ_nonempty)

theorem maximumAt_spec {A : Type*} [Nonempty A] [Fintype A] (f : A → ℝ) (a : A) :
    f a ≤ f (maximumAt f) :=
  (Classical.choose_spec (univ.exists_max_image f univ_nonempty)).2 a (mem_univ a)

def minimumAt {A : Type*} [Nonempty A] [Fintype A] (f : A → ℝ) : A :=
  maximumAt fun a => -(f a)

def minimumValue {A : Type*} [Nonempty A] [Fintype A] (f : A → ℝ) : ℝ :=
  f (minimumAt f)

theorem minimumValue_le {A : Type*} [Nonempty A] [Fintype A] (f : A → ℝ) (a : A) :
    minimumValue f ≤ f a := by
  have h := maximumAt_spec (fun a => -(f a)) a
  simpa [minimumValue, minimumAt] using h

theorem margin_criterion (v : (l : L) → E l → ℝ) :
    (∀ (S : Finset L) (s : (l : L) → E l), ∑ l ∈ S, v l (s l) ≤ 1) ↔
    (∀ (p : (l : L) → E l → ℝ), (∀ l x, 0 ≤ p l x) →
      ∃ b : L, (∑ l, ∑ x, p l x * v l x) ≤ ∑ x, p b x) := by
  classical
  constructor
  · intro hs p hp
    let s (l : L) := maximumAt (v l)
    let mass (l : L) := ∑ x, p l x
    let b := maximumAt mass
    let S := univ.filter (fun l => 0 < v l (s l))
    have hm (l : L) : 0 ≤ mass l := sum_nonneg (fun x _ => hp l x)
    refine ⟨b, ?_⟩
    calc
      (∑ l, ∑ x, p l x * v l x) ≤ ∑ l, mass l * v l (s l) := by
        apply sum_le_sum
        intro l hl
        simpa [mass, sum_mul] using
          (sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left
            (maximumAt_spec (v l) x) (hp l x)))
      _ ≤ ∑ l, (if 0 < v l (s l) then mass b * v l (s l) else 0) := by
        apply sum_le_sum
        intro l hl
        split
        next h => exact mul_le_mul_of_nonneg_right (maximumAt_spec mass l) h.le
        next h => exact mul_nonpos_of_nonneg_of_nonpos (hm l) (le_of_not_gt h)
      _ = mass b * (∑ l ∈ S, v l (s l)) := by rw [mul_sum, sum_filter]
      _ ≤ mass b * 1 := mul_le_mul_of_nonneg_left (hs S s) (hm b)
      _ = ∑ x, p b x := mul_one _
  · intro h S s
    let p (l : L) (x : E l) : ℝ := if l ∈ S then (if x = s l then 1 else 0) else 0
    have hp (l : L) (x : E l) : 0 ≤ p l x := by
      simp only [p]; split <;> (try split) <;> norm_num
    obtain ⟨b, hb⟩ := h p hp
    have cell (l : L) : (∑ x, p l x * v l x) = if l ∈ S then v l (s l) else 0 := by
      by_cases hl : l ∈ S <;> simp [p, hl, ite_mul]
    have mass_le : (∑ x, p b x) ≤ 1 := by
      by_cases hb : b ∈ S <;> simp [p, hb]
    simp_rw [cell] at hb
    simpa using (hb.trans mass_le)

def totalMass (p : (l : L) → E l → ℝ) : ℝ := ∑ l, ∑ x, p l x
def targetRisk (p : (l : L) → E l → ℝ) : ℝ :=
  minimumValue fun l => totalMass p - ∑ x, p l x
def costRisk (p d : (l : L) → E l → ℝ) : ℝ := ∑ l, ∑ x, p l x * d l x

theorem cost_criterion (C : ℝ) (d : (l : L) → E l → ℝ) :
    (∀ (S : Finset L) (s : (l : L) → E l), (S.card : ℝ) - 1 ≤ C * ∑ l ∈ S, d l (s l)) ↔
    (∀ (p : (l : L) → E l → ℝ), (∀ l x, 0 ≤ p l x) → targetRisk p ≤ C * costRisk p d) := by
  classical
  let v (l : L) (x : E l) := 1 - C * d l x
  have su (S : Finset L) (s : (l : L) → E l) :
      ∑ l ∈ S, v l (s l) = S.card - C * ∑ l ∈ S, d l (s l) := by
    simp [v, sum_sub_distrib, mul_sum]
  have mu (p : (l : L) → E l → ℝ) :
      (∑ l, ∑ x, p l x * v l x) = totalMass p - C * costRisk p d := by
    simp only [v, mul_sub, mul_one, sum_sub_distrib, totalMass, costRisk, mul_sum]
    congr 1
    apply sum_congr rfl
    intro l hl
    apply sum_congr rfl
    intro x hx
    ring
  constructor
  · intro hs p hp
    have h (S : Finset L) (s : (l : L) → E l) : ∑ l ∈ S, v l (s l) ≤ 1 := by
      rw [su]; linarith [hs S s]
    obtain ⟨b,hb⟩ := (margin_criterion v).mp h p hp
    rw [mu] at hb
    have ht := minimumValue_le (fun l => totalMass p - ∑ x, p l x) b
    change targetRisk p ≤ totalMass p - ∑ x, p b x at ht
    linarith
  · intro h S s
    have h' (p : (l : L) → E l → ℝ) (hp : ∀ l x, 0 ≤ p l x) :
        ∃ b : L, (∑ l, ∑ x, p l x * v l x) ≤ ∑ x, p b x := by
      let b := minimumAt (fun l => totalMass p - ∑ x, p l x)
      refine ⟨b, ?_⟩
      rw [mu]
      have ht : totalMass p - ∑ x, p b x ≤ C * costRisk p d := h p hp
      linarith
    have hh := (margin_criterion v).mpr h' S s
    rw [su] at hh
    linarith

variable {J : Type*} [Fintype J] {A : J → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]

/-- Taking each column minimum separately is equivalent to enforcing the
inequality for every full tuple of answers. -/
theorem coordinate_minimum (u C : ℝ) (hC : 0 ≤ C) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (f : (j : J) → A j → ℝ) :
    (u ≤ C * ∑ j, w j * minimumValue (f j)) ↔
    (∀ a : (j : J) → A j, u ≤ C * ∑ j, w j * f j (a j)) := by
  constructor
  · intro h a
    exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (minimumValue_le (f j) (a j)) (hw j))) hC)
  · intro h
    exact h (fun j => minimumAt (f j))

variable (w : J → ℝ) (loss : (j : J) → A j → (l : L) → E l → ℝ)

def strategyCost (a : (j : J) → A j) (l : L) (x : E l) : ℝ :=
  ∑ j, w j * loss j (a j) l x

def subsetCost (S : Finset L) (s : (l : L) → E l) : ℝ :=
  ∑ j, w j * minimumValue (fun a => ∑ l ∈ S, loss j a l (s l))

def auditRisk (p : (l : L) → E l → ℝ) : ℝ :=
  ∑ j, w j * minimumValue (fun a => costRisk p (loss j a))

omit [Fintype L] [Nonempty L] [∀ l, Fintype (E l)] [∀ l, Nonempty (E l)] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] in
theorem column_sum (S : Finset L) (s : (l : L) → E l) (a : (j : J) → A j) :
    (∑ l ∈ S, strategyCost w loss a l (s l)) = ∑ j, w j * ∑ l ∈ S, loss j (a j) l (s l) := by
  simp only [strategyCost, mul_sum]
  exact sum_comm

omit [Nonempty L] [∀ l, Nonempty (E l)] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] in
theorem risk_sum (p : (l : L) → E l → ℝ) (a : (j : J) → A j) :
    costRisk p (strategyCost w loss a) = ∑ j, w j * costRisk p (loss j (a j)) := by
  simp only [costRisk, strategyCost, mul_sum]
  calc
    (∑ l, ∑ x, ∑ j, p l x * (w j * loss j (a j) l x)) =
      ∑ l, ∑ j, ∑ x, w j * (p l x * loss j (a j) l x) := by
        apply sum_congr rfl; intro l hl
        rw [sum_comm]
        simp only [mul_left_comm]
    _ = _ := sum_comm

/-- The exact finite-subset sharp coefficient in denominator-free form:
this is an equivalence for *each* nonnegative candidate C. The right hand
side is over all nonnegative real posterior masses, not a probability grid.
It even permits any real additive query/action costs. -/
theorem sharp_coefficient (C : ℝ) (hC : 0 ≤ C) (hw : ∀ j, 0 ≤ w j) :
    (∀ (S : Finset L) (s : (l : L) → E l), (S.card : ℝ) - 1 ≤ C * subsetCost w loss S s) ↔
    (∀ (p : (l : L) → E l → ℝ), (∀ l x, 0 ≤ p l x) →
      targetRisk p ≤ C * auditRisk w loss p) := by
  constructor
  · intro h p hp
    apply (coordinate_minimum _ _ hC w hw _).mpr
    intro a
    rw [← risk_sum]
    apply (cost_criterion C (strategyCost w loss a)).mp _ p hp
    intro S s
    rw [column_sum]
    exact (coordinate_minimum _ _ hC w hw _).mp (h S s) a
  · intro h S s
    apply (coordinate_minimum _ _ hC w hw _).mpr
    intro a
    rw [← column_sum]
    apply (cost_criterion C (strategyCost w loss a)).mpr _ S s
    intro p hp
    rw [risk_sum]
    exact (coordinate_minimum _ _ hC w hw _).mp (h p hp) a

/-- Finite records are handled by their joint masses, without division at
zero-probability records. The reverse direction uses a single record value. -/
theorem record_sharp_coefficient (C : ℝ) (hC : 0 ≤ C) (hw : ∀ j, 0 ≤ w j) :
    (∀ (S : Finset L) (s : (l : L) → E l), (S.card : ℝ) - 1 ≤ C * subsetCost w loss S s) ↔
    (∀ (R : Type) [Fintype R] (p : R → (l : L) → E l → ℝ), (∀ r l x, 0 ≤ p r l x) →
      (∑ r, targetRisk (p r)) ≤ C * ∑ r, auditRisk w loss (p r)) := by
  constructor
  · intro hs R inst p hp
    rw [mul_sum]
    exact sum_le_sum (fun r _ => (sharp_coefficient w loss C hC hw).mp hs (p r) (hp r))
  · intro h
    apply (sharp_coefficient w loss C hC hw).mpr
    intro p hp
    simpa using h Unit (fun _ => p) (fun _ => hp)

section Questions
variable [∀ j, DecidableEq (A j)]
def incorrect (f : (j : J) → (l : L) → E l → A j)
    (j : J) (a : A j) (l : L) (x : E l) : ℝ :=
  if f j l x = a then 0 else 1

/-- The minimized loss in a subset is exactly the number outside a largest
answer cell, for arbitrary finite answer alphabets. -/
theorem missed_cardinality (f : (j : J) → (l : L) → E l → A j)
    (S : Finset L) (s : (l : L) → E l) (j : J) :
    minimumValue (fun a => ∑ l ∈ S, incorrect f j a l (s l)) =
    (S.card : ℝ) - ((S.filter (fun l => f j l (s l) =
       maximumAt (fun a => ((S.filter (fun l => f j l (s l) = a)).card : ℝ)))).card : ℝ) := by
  classical
  let hits (a : A j) : ℝ := ((S.filter (fun l => f j l (s l) = a)).card : ℝ)
  have ident (a : A j) : (∑ l ∈ S, incorrect f j a l (s l)) = S.card - hits a := by
    have hc : hits a = ∑ l ∈ S, (if f j l (s l) = a then (1 : ℝ) else 0) := by
      simp only [hits, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hc]
    have h1 : (S.card : ℝ) = ∑ _l ∈ S, (1 : ℝ) := by simp
    rw [h1, ← sum_sub_distrib]
    apply sum_congr rfl; intro l hl
    simp only [incorrect]; split <;> norm_num
  change _ = S.card - hits (maximumAt hits)
  apply le_antisymm
  · exact (minimumValue_le _ (maximumAt hits)).trans_eq (ident _)
  · unfold minimumValue
    dsimp only
    rw [ident]
    exact sub_le_sub_left (maximumAt_spec hits _) _

end Questions

variable [DecidableEq L]
def listRatio (P : Finset L × ((l : L) → E l)) : ℝ :=
  if 2 ≤ P.1.card then ((P.1.card : ℝ)-1) / subsetCost w loss P.1 P.2 else 0

/-- For a separating catalogue, compute the least valid C by a single
finite maximum. Empty lists and singleton lists contribute zero. -/
theorem maximum_ratio_iff (C : ℝ) (hC : 0 ≤ C) (hw : ∀ j, 0 ≤ w j)
    (hn : ∀ S s, 0 ≤ subsetCost w loss S s)
    (hsep : ∀ (S : Finset L) s, 2 ≤ S.card → 0 < subsetCost w loss S s) :
    (listRatio w loss (maximumAt (listRatio w loss)) ≤ C) ↔
    (∀ (p : (l : L) → E l → ℝ), (∀ l x, 0 ≤ p l x) →
        targetRisk p ≤ C * auditRisk w loss p) := by
  rw [← sharp_coefficient w loss C hC hw]
  constructor
  · intro h S s
    by_cases hk : 2 ≤ S.card
    · have htop := (maximumAt_spec (listRatio w loss) (S,s)).trans h
      simpa [listRatio, hk, div_le_iff₀ (hsep S s hk)] using htop
    · have hk' : (S.card : ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
      have hp := mul_nonneg hC (hn S s)
      linarith
  · intro h
    let P := maximumAt (listRatio w loss)
    change listRatio w loss P ≤ C
    by_cases hk : 2 ≤ P.1.card
    · simpa [listRatio, hk, div_le_iff₀ (hsep P.1 P.2 hk)] using h P.1 P.2
    · simpa [listRatio, hk] using hC

/-- An indistinguishable cross-label list precludes every finite C. -/
theorem zero_cost_obstruction (C : ℝ) (hC : 0 ≤ C) (hw : ∀ j, 0 ≤ w j)
    (S : Finset L) (s : (l : L) → E l) (hk : 2 ≤ S.card)
    (hz : subsetCost w loss S s = 0) :
    ¬ (∀ (p : (l : L) → E l → ℝ), (∀ l x, 0 ≤ p l x) →
        targetRisk p ≤ C * auditRisk w loss p) := by
  intro h
  have ho := (sharp_coefficient w loss C hC hw).mpr h S s
  rw [hz, mul_zero] at ho
  have hk' : (2:ℝ) ≤ S.card := by exact_mod_cast hk
  linarith

#print axioms maximum_ratio_iff
#print axioms zero_cost_obstruction

#print axioms margin_criterion
#print axioms sharp_coefficient
#print axioms record_sharp_coefficient
#print axioms missed_cardinality
end
end Verification
