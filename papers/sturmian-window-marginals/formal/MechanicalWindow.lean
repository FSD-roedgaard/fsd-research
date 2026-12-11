import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Zero-based mechanical words. All phase atoms in this module lie in [0,1).
The conditional branch uses a weak inequality at the cut (right-hand coding). -/
namespace MechanicalWindow
open Finset
noncomputable section

def bit (t α : ℝ) (i : ℕ) : ℤ :=
  ⌊t + ((i + 1 : ℕ) : ℝ) * α⌋ - ⌊t + (i : ℝ) * α⌋

theorem prefix_telescope (t α : ℝ) (j : ℕ) :
    (∑ i ∈ range j, bit t α i) = ⌊t + (j : ℝ) * α⌋ - ⌊t⌋ := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih, bit]; ring

theorem floor_split (t u : ℝ) (tlo : 0 ≤ t) (thi : t < 1) :
    ⌊t + u⌋ = ⌊u⌋ + if 1 - Int.fract u ≤ t then 1 else 0 := by
  have a := Int.fract_nonneg u
  have b := Int.fract_lt_one u
  have c := Int.floor_add_fract u
  by_cases h : 1 - Int.fract u ≤ t
  · rw [if_pos h, Int.floor_eq_iff, Int.cast_add, Int.cast_one]
    constructor <;> linarith
  · rw [if_neg h, add_zero, Int.floor_eq_iff]
    constructor <;> linarith

theorem prefix_count (t α : ℝ) (tlo : 0 ≤ t) (thi : t < 1) (j : ℕ) :
    (∑ i ∈ range j, bit t α i) =
        ⌊(j : ℝ)*α⌋ + if 1 - Int.fract ((j : ℝ)*α) ≤ t then 1 else 0 := by
  rw [prefix_telescope, Int.floor_eq_zero_iff.mpr ⟨tlo,thi⟩, sub_zero, floor_split t _ tlo thi]

/-- For finite phase distributions the mean of the first j bit readings gives
the tail probability at the real rotation cut, with no uniformity assumption. -/
theorem expected_prefix {Ω : Type*} [Fintype Ω] (w phase : Ω → ℝ)
    (norm : ∑ o, w o = 1) (hlo : ∀ o, 0 ≤ phase o) (hhi : ∀ o, phase o < 1)
    (α : ℝ) (j : ℕ) :
    (∑ i ∈ range j, ∑ o, w o * ((bit (phase o) α i : ℤ) : ℝ)) =
      (⌊(j : ℝ)*α⌋ : ℝ) + ∑ o, if 1 - Int.fract ((j : ℝ)*α) ≤ phase o then w o else 0 := by
  rw [sum_comm]
  calc
    _ = ∑ o, w o * ( ( (∑ i ∈ range j, bit (phase o) α i) : ℤ) : ℝ) := by
      apply sum_congr rfl
      intro o _
      rw [Int.cast_sum, mul_sum]
    _ = ∑ o, (w o * (⌊(j : ℝ)*α⌋ : ℝ) +
          (if 1 - Int.fract ((j : ℝ)*α) ≤ phase o then w o else 0)) := by
      apply sum_congr rfl
      intro o _
      rw [prefix_count (phase o) α (hlo o) (hhi o)]
      split <;> simp [mul_add]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, norm, one_mul]

def cumulative (error : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, error i

theorem prefix_step_bound {e : ℕ → ℝ} {η : ℝ}
    (he : ∀ i, |e i| ≤ η) (j k : ℕ) :
    |cumulative e (j+k) - cumulative e j| ≤ (k : ℝ)*η := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := abs_sub_le (cumulative e (j+k+1)) (cumulative e (j+k)) (cumulative e j)
    have hstep : |cumulative e (j+k+1) - cumulative e (j+k)| ≤ η := by
      simpa [cumulative, sum_range_succ] using he (j+k)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ht.trans (by linarith)

theorem prefix_bound {e : ℕ → ℝ} {η : ℝ} (he : ∀ i, |e i| ≤ η) (j k : ℕ) :
    |cumulative e j - cumulative e k| ≤ |(j : ℝ)-(k : ℝ)| * η := by
  rcases le_total k j with h | h
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
    simpa [Nat.cast_add, abs_of_nonneg hl] using prefix_step_bound he k l
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [abs_sub_comm (cumulative e j), abs_sub_comm (j : ℝ)]
    have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
    simpa [Nat.cast_add, abs_of_nonneg hl] using prefix_step_bound he j l

/-- The half L1 sum for any ordered list of pairs of cuts is controlled by
half their index variation times coordinate tolerance. -/
theorem path_bound {e : ℕ → ℝ} {η : ℝ} (he : ∀ i, |e i| ≤ η)
    (label : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, |cumulative e (label i) - cumulative e (label (i+1))|) / 2 ≤
    ((∑ i ∈ range n, |(label i : ℝ) - (label (i+1) : ℝ)|) * η) / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sum_mul]
  exact sum_le_sum fun i _ => prefix_bound he _ _

theorem constant_error_attains {η : ℝ} (hη : 0 ≤ η)
    (label : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, |cumulative (fun _ => η) (label i) -
        cumulative (fun _ => η) (label (i+1))|) / 2 =
    ((∑ i ∈ range n, |(label i : ℝ)-(label (i+1) : ℝ)|) * η) / 2 := by
  rw [sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [cumulative, nsmul_eq_mul, ← sub_mul, abs_mul, abs_of_nonneg hη]

theorem min_area (L b d : ℝ) :
    b*d - (b+d-(L+1))*min b d = min b d*(L+1-min b d) := by
  rcases le_total b d with h | h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; ring

#print axioms expected_prefix
#print axioms path_bound
#print axioms constant_error_attains
#print axioms min_area

inductive Cut
  | left
  | interior (j : ℕ)
  | right

def cutLabel : Cut → ℕ
  | .left => 0
  | .interior j => j
  | .right => 0

def cutPoint (α : ℝ) : Cut → ℝ
  | .left => 0
  | .interior j => 1 - Int.fract ((j : ℝ)*α)
  | .right => 1

variable {Ω : Type*} [Fintype Ω]

def tail (w phase : Ω → ℝ) (a : ℝ) := ∑ o, if a ≤ phase o then w o else 0

def cellMass (w phase : Ω → ℝ) (a b : ℝ) :=
  ∑ o, if a ≤ phase o ∧ phase o < b then w o else 0

theorem cell_eq_sub (w phase : Ω → ℝ) {a b : ℝ} (h : a ≤ b) :
    cellMass w phase a b = tail w phase a - tail w phase b := by
  classical
  unfold cellMass tail
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro o _
  by_cases h1 : a ≤ phase o
  · by_cases h2 : b ≤ phase o
    · simp [h1,h2,not_lt.mpr h2]
    · simp [h1,h2,lt_of_not_ge h2]
  · have h2 : ¬ b ≤ phase o := fun hb => h1 (h.trans hb)
    simp [h1,h2]

def meanBit (w phase : Ω → ℝ) (α : ℝ) (i : ℕ) :=
  ∑ o, w o * ((bit (phase o) α i : ℤ) : ℝ)

theorem tail_error (w v phase : Ω → ℝ) (hw : ∑ o, w o = 1) (hv : ∑ o, v o = 1)
    (lo : ∀ o, 0 ≤ phase o) (hi : ∀ o, phase o < 1) (α : ℝ) (c : Cut) :
    tail w phase (cutPoint α c) - tail v phase (cutPoint α c) =
      cumulative (fun i => meanBit w phase α i - meanBit v phase α i) (cutLabel c) := by
  cases c with
  | left => simp [tail,cutPoint,cutLabel,cumulative,lo,hw,hv]
  | right =>
    have h2 : ∀ o, ¬ (1 : ℝ) ≤ phase o := fun o => not_le.mpr (hi o)
    simp [tail,cutPoint,cutLabel,cumulative,h2]
  | interior j =>
    unfold cutLabel cumulative meanBit
    rw [sum_sub_distrib, expected_prefix w phase hw lo hi, expected_prefix v phase hv lo hi]
    unfold tail cutPoint
    ring

/-- Any sorted path through the mechanical cuts, including the two endpoints,
obeys the observed half-L1 bound. If it lists every distinct cut in order
this is the TV of the full half-open-cell laws. -/
theorem mechanical_cell_error (w v phase : Ω → ℝ)
    (hw : ∑ o, w o = 1) (hv : ∑ o, v o = 1)
    (lo : ∀ o, 0 ≤ phase o) (hi : ∀ o, phase o < 1) (α η : ℝ)
    (L : ℕ) (hη : 0 ≤ η)
    (err : ∀ i < L, |meanBit w phase α i - meanBit v phase α i| ≤ η)
    (cuts : ℕ → Cut) (n : ℕ) (inWindow : ∀ i ≤ n, cutLabel (cuts i) ≤ L)
    (ordered : ∀ i < n, cutPoint α (cuts i) ≤ cutPoint α (cuts (i+1))) :
    (∑ i ∈ range n, |cellMass w phase (cutPoint α (cuts i)) (cutPoint α (cuts (i+1))) -
                    cellMass v phase (cutPoint α (cuts i)) (cutPoint α (cuts (i+1)))|) / 2 ≤
      ((∑ i ∈ range n, |(cutLabel (cuts i) : ℝ) - (cutLabel (cuts (i+1)) : ℝ)|) * η) / 2 := by
  have eq : ∀ i < n, cellMass w phase (cutPoint α (cuts i)) (cutPoint α (cuts (i+1))) -
                    cellMass v phase (cutPoint α (cuts i)) (cutPoint α (cuts (i+1))) =
      cumulative (fun k => meanBit w phase α k-meanBit v phase α k) (cutLabel (cuts i)) -
      cumulative (fun k => meanBit w phase α k-meanBit v phase α k) (cutLabel (cuts (i+1))) := by
    intro i hi'
    rw [cell_eq_sub w phase (ordered i hi'), cell_eq_sub v phase (ordered i hi'),
      ← tail_error w v phase hw hv lo hi α (cuts i),
      ← tail_error w v phase hw hv lo hi α (cuts (i+1))]
    ring
  let clipped (i : ℕ) : ℝ := if i < L then meanBit w phase α i - meanBit v phase α i else 0
  have clippedBound : ∀ i, |clipped i| ≤ η := by
    intro i
    by_cases h : i < L
    · simpa [clipped,h] using err i h
    · simpa [clipped,h] using hη
  have agree (j : ℕ) (hj : j ≤ L) :
      cumulative (fun k => meanBit w phase α k - meanBit v phase α k) j =
      cumulative clipped j := by
    apply sum_congr rfl
    intro i hi'
    have h : i < L := lt_of_lt_of_le (mem_range.mp hi') hj
    simp [clipped,h]
  have h := path_bound clippedBound (fun i => cutLabel (cuts i)) n
  apply le_trans _ h
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hmem
  have hi' := mem_range.mp hmem
  rw [eq i hi', agree _ (inWindow i hi'.le), agree _ (inWindow (i+1) hi')]


#print axioms mechanical_cell_error

/-- Agreement of all L observed bits is equivalent to agreement on all phase
cut side tests through L. Thus the nonempty cells of the sorted distinct cuts
are exactly the classes of phases giving the same length-L word. -/
theorem word_eq_iff_cut_tests (s t α : ℝ) (slo : 0 ≤ s) (shi : s < 1)
    (tlo : 0 ≤ t) (thi : t < 1) (L : ℕ) :
    (∀ i < L, bit s α i = bit t α i) ↔
    (∀ j ≤ L, (1 - Int.fract ((j : ℝ)*α) ≤ s ↔
                   1 - Int.fract ((j : ℝ)*α) ≤ t)) := by
  constructor
  · intro bits j hj
    have heq : (∑ i ∈ range j, bit s α i) = ∑ i ∈ range j, bit t α i :=
      sum_congr rfl fun i hi => bits i (lt_of_lt_of_le (mem_range.mp hi) hj)
    rw [prefix_count s α slo shi j, prefix_count t α tlo thi j] at heq
    by_cases hs : 1 - Int.fract ((j : ℝ)*α) ≤ s <;>
      by_cases ht : 1 - Int.fract ((j : ℝ)*α) ≤ t <;> simp [hs,ht] at *
  · intro tests
    have heq (j : ℕ) (hj : j ≤ L) :
        (∑ i ∈ range j, bit s α i) = ∑ i ∈ range j, bit t α i := by
      rw [prefix_count s α slo shi, prefix_count t α tlo thi]
      by_cases hs : 1 - Int.fract ((j : ℝ)*α) ≤ s
      · simp [hs, (tests j hj).mp hs]
      · have ht : ¬(1 - Int.fract ((j : ℝ)*α) ≤ t) := fun h => hs ((tests j hj).mpr h)
        rw [if_neg hs, if_neg ht]
    intro i hi
    have h := heq (i+1) hi
    rw [sum_range_succ, sum_range_succ, heq i hi.le] at h
    exact add_left_cancel h

#print axioms word_eq_iff_cut_tests

end
end MechanicalWindow
