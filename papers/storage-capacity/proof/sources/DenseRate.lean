import DirectSum
import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.Order.Floor.Ring

namespace C03Dense
open Filter Set
open scoped Topology

noncomputable def used (a : ℝ) (m : ℕ) : ℝ := C03Rate.optimum m ⌊a*m⌋₊

theorem budget_split (a : ℝ) (ha : 0 ≤ a) (m n : ℕ) :
    ⌊a*m⌋₊ + ⌊a*n⌋₊ ≤ ⌊a*(m+n : ℕ)⌋₊ := by
  rw [Nat.cast_add,mul_add]
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact add_le_add (Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _)))
    (Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _)))

theorem subadd (a : ℝ) (ha : 0 ≤ a) : Subadditive (used a) := by
  intro m n
  have gate := C03Rate.monotone_budget (m:=m+n) (budget_split a ha m n)
  have seq := C03Rate.subadditive m n ⌊a*m⌋₊ ⌊a*n⌋₊
  unfold used
  exact_mod_cast gate.trans seq

theorem bounded (a : ℝ) : BddBelow (Set.range (fun n : ℕ => used a n / n)) := by
  refine ⟨0,?_⟩
  rintro x ⟨n,rfl⟩
  unfold used
  positivity

theorem rate_exists (a : ℝ) (ha : 0 ≤ a) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => used a n / n) atTop (𝓝 L) ∧
    ∀ n : ℕ, n ≠ 0 → L ≤ used a n / n :=
  ⟨(subadd a ha).lim,(subadd a ha).tendsto_lim (bounded a),
    fun _ h => (subadd a ha).lim_le_div (bounded a) h⟩

#print axioms budget_split
#print axioms rate_exists
end C03Dense
