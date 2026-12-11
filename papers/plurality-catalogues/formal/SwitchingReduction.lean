import BinaryBayes
import SubsetAndSwitching
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp


namespace SignSwitching
open Finset BinaryRecognition Verification
open scoped BigOperators
noncomputable section

variable {R J : Type*} [Fintype R] [Fintype J]
abbrev Cards (R : Type*) := R ⊕ R

def fromMatrix (A : R → J → Bool) (j : J) (r : Cards R) : Bool :=
  Sum.elim (fun i => A i j) (fun i => !(A i j)) r

def patternCost {V : Type*} (q : J → V → Bool) (S : Finset V) (y : J → Bool) : ℝ :=
  ∑ v ∈ S, ∑ j, unequal (q j v) (y j)

def coordCost {V : Type*} (q : J → V → Bool) (S : Finset V) : ℝ :=
  ∑ j, (minority S (q j) : ℝ)

theorem centerCost {V : Type*} [Nonempty V] [Fintype V] (q : J → V → Bool) (S : Finset V) :
    (∀ y, coordCost q S ≤ patternCost q S y) ∧
    ∃ y, coordCost q S = patternCost q S y := by
  classical
  let f (j : J) (a : Bool) := ∑ v ∈ S, unequal (q j v) a
  have hD : coordCost q S = ∑ j, minimumValue (f j) := by
    have he := binary_subset_cost (fun _ : J => (1:ℝ)) q S (fun _ => ())
    simpa [coordCost, subsetCost, f, questionLoss, unequal, mean] using he.symm
  have hY (y : J → Bool) : patternCost q S y = ∑ j, f j (y j) := by
    unfold patternCost f
    exact sum_comm
  constructor
  · intro y
    rw [hD,hY]
    exact sum_le_sum (fun j _ => minimumValue_le _ _)
  · refine ⟨fun j => minimumAt (f j), ?_⟩
    rw [hD,hY]
    rfl

theorem singletonCost {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (hk : 2 ≤ S.card) : (∑ a, (minority S (fun x => decide (x=a)) : ℝ)) = S.card := by
  classical
  have pt (a : V) : (minority S (fun x => decide (x=a)) : ℝ) = if a∈S then 1 else 0 := by
    by_cases ha : a∈S
    · simp [minority, positives, Finset.filter_eq', ha, show 1 ≤ S.card-1 by omega]
    · simp [minority, positives, Finset.filter_eq', ha]
  simp_rw [pt]
  simp

def switchingScore (A : R → J → Bool) (y : J → Bool) (r : R) : ℝ :=
  ∑ j, sign (A r j)*sign (y j)

def signedRow (q : J → Cards R → Bool) (y : J → Bool) (v : Cards R) : ℝ :=
  ∑ j, sign (q j v)*sign (y j)

theorem scoreVsDistance {V : Type*} (q : J → V → Bool) (S : Finset V) (y : J → Bool) :
    (∑ v ∈ S, ∑ j, sign (q j v)*sign (y j)) =
    (Fintype.card J : ℝ)*S.card - 2*patternCost q S y := by
  have h (v : V) (j : J) : sign (q j v)*sign (y j) = 1-2*unequal (q j v) (y j) := by
    cases a : q j v <;> cases b : y j <;> norm_num [sign,unequal]
  simp_rw [h]
  simp [sum_sub_distrib, ← mul_sum, patternCost]
  ring

omit [Fintype R] in
theorem splitRows (A : R → J → Bool) (S : Finset (Cards R)) (y : J → Bool) :
    (∑ v ∈ S, signedRow (fromMatrix A) y v) =
      (∑ i ∈ S.toLeft, switchingScore A y i) - ∑ i ∈ S.toRight, switchingScore A y i := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  have neg (i : R) : signedRow (fromMatrix A) y (Sum.inr i) = -(switchingScore A y i) := by
    unfold signedRow switchingScore
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    cases e : A i j <;> cases b : y j <;> norm_num [fromMatrix,e,sign,b]
  simp_rw [neg]
  rw [sum_neg_distrib]
  rfl

/-- Raw minority sum of all concrete columns of the constructed catalogue. -/
def gadgetCost [DecidableEq R] (A : R → J → Bool) (K : ℝ) (S : Finset (Cards R)) : ℝ :=
  2 * coordCost (fromMatrix A) S +
  (K-Fintype.card J) * ∑ a, (minority S (fun x => decide (x=a)) : ℝ)

theorem switchingReduction [Nonempty R] [DecidableEq R] (A : R → J → Bool) (K : ℝ)
    (hK : (Fintype.card J : ℝ) < K) :
    (∃ S : Finset (Cards R), 2 ≤ S.card ∧ gadgetCost A K S ≤ K*((S.card : ℝ)-1)) ↔
    (∃ y : J → Bool, K ≤ ∑ i, |switchingScore A y i|) := by
  classical
  let q := fromMatrix A
  constructor
  · rintro ⟨S,hcard,hg⟩
    obtain ⟨y,hey⟩ := (centerCost q S).2
    refine ⟨y, (switchingSubset univ (switchingScore A y) K).mp
      ⟨S.toLeft, subset_univ _, S.toRight, subset_univ _, ?_⟩⟩
    rw [← splitRows]
    unfold gadgetCost at hg
    rw [singletonCost _ hcard] at hg
    change 2*coordCost q S+_≤_ at hg
    rw [hey] at hg
    change K ≤ ∑ v ∈ S, ∑ j, sign (q j v)*sign (y j)
    rw [scoreVsDistance]
    exact (singletonThresholdAlgebra _ _ _ _).mp hg
  · rintro ⟨y,hy⟩
    obtain ⟨p,_,n,_,hs⟩ := (switchingSubset univ (switchingScore A y) K).mpr hy
    let S := p.disjSum n
    have hv : K ≤ ∑ v ∈ S, signedRow q y v := by
      change K ≤ ∑ v ∈ S, signedRow (fromMatrix A) y v
      rw [splitRows]
      simpa [S] using hs
    have hcard : 2 ≤ S.card := by
      by_contra! h
      have kk : (S.card : ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
      have row (v : Cards R) : signedRow q y v ≤ Fintype.card J := by
        have he (j : J) : sign (q j v)*sign (y j) ≤ 1 := by
          cases a : q j v <;> cases b : y j <;> norm_num [sign]
        simpa [signedRow] using Finset.sum_le_sum (s := (univ : Finset J)) (fun j _ => he j)
      have cap := sum_le_sum (s := S) (fun v _ => row v)
      simp only [sum_const, nsmul_eq_mul] at cap
      nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card J) (α := ℝ)) (sub_nonneg.mpr kk)]
    refine ⟨S,hcard,?_⟩
    unfold gadgetCost
    rw [singletonCost _ hcard]
    apply (singletonThresholdAlgebra _ _ _ _).mpr
    change K ≤ ∑ v ∈ S, ∑ j, sign (q j v)*sign (y j) at hv
    rw [scoreVsDistance] at hv
    have he := (centerCost q S).1 y
    change K ≤ (Fintype.card J : ℝ) * S.card - 2*coordCost q S
    linarith

theorem optimizeSigns (w : R → ℝ) (K : ℝ) :
    K ≤ ∑ i, |w i| ↔ ∃ x : R → Bool, K ≤ ∑ i, sign (x i)*w i := by
  classical
  constructor
  · intro h
    refine ⟨fun i => decide (0 ≤ w i), ?_⟩
    have e (i : R) : sign (decide (0 ≤ w i))*w i = |w i| := by
      by_cases h' : 0 ≤ w i
      · simp [h', sign, abs_of_nonneg h']
      · simp [h', sign, abs_of_nonpos (le_of_not_ge h')]
    simpa only [e] using h
  · rintro ⟨x,h⟩
    refine h.trans (sum_le_sum (fun i _ => ?_))
    cases hx : x i
    · simpa [sign] using neg_le_abs (w i)
    · simpa [sign] using le_abs_self (w i)

/-- Human-facing threshold W/K: the left side is the exact all-list witness
criterion, after normalizing total question mass to 1. On the right is the
bilinear sign-switching decision on the original binary matrix. -/
theorem normalizedSwitchingThreshold [Nonempty R] [DecidableEq R] (A : R → J → Bool)
    (K W : ℝ) (hK : (Fintype.card J : ℝ) < K) (hW : 0 < W) :
    (∃ S : Finset (Cards R), 2 ≤ S.card ∧
      (W/K)*(gadgetCost A K S/W) ≤ (S.card : ℝ)-1) ↔
    ∃ x : R → Bool, ∃ y : J → Bool,
      K ≤ ∑ i, sign (x i) * ∑ j, sign (A i j)*sign (y j) := by
  have kp : 0 < K := lt_of_le_of_lt (Nat.cast_nonneg _) hK
  have ident (v : ℝ) : (W/K)*(v/W) = v/K := by field_simp; ring
  simp only [ident, div_le_iff₀ kp]
  simp_rw [mul_comm (_-1) K]
  rw [switchingReduction _ _ hK]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨x,hx⟩ := (optimizeSigns _ _).mp h
    exact ⟨x,y,hx⟩
  · rintro ⟨x,y,h⟩
    exact ⟨y,(optimizeSigns _ _).mpr ⟨x,h⟩⟩

#print axioms centerCost
#print axioms singletonCost
#print axioms switchingReduction
#print axioms normalizedSwitchingThreshold
end
end SignSwitching
