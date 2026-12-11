import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A systematic linear chart for the kernel of any list of mixed raw equations. -/
namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
abbrev Raw (I F : Type*) := I → F
abbrev Endo (I F : Type*) [Field F] := Raw I F →ₗ[F] Raw I F
abbrev Row (I F : Type*) [Field F] := Raw I F →ₗ[F] F
abbrev Eqn (I F : Type*) [Field F] := Row I F × Row I F

def unit (i : I) : Raw I F := Pi.single i 1

theorem exists_pivot (a : Row I F) (ha : a ≠ 0) : ∃ i, a (unit i) ≠ 0 := by
  by_contra! h
  apply ha
  apply LinearMap.ext
  intro x
  have dec : (∑ i, x i • unit (F := F) i) = x := by
    ext j
    simp [unit, Finset.sum_apply, Pi.single_apply]
  have H := congrArg a dec
  simpa [h] using H.symm

def eraseRow (i : I) (a : Row I F) : Endo I F :=
  LinearMap.id - a.smulRight ((a (unit i))⁻¹ • unit i)

theorem erase_eval (i : I) (a : Row I F) (x : Raw I F) :
    eraseRow i a x = x - (a x / a (unit i)) • unit i := by
  simp [eraseRow, smul_smul, div_eq_mul_inv]

theorem erase_ker (i : I) (a : Row I F) (h : a (unit i) ≠ 0) (x : Raw I F) :
    a (eraseRow i a x) = 0 := by
  simp [erase_eval, h]

theorem erase_else (i j : I) (h : j ≠ i) (a : Row I F) (x : Raw I F) :
    eraseRow i a x j = x j := by
  simp [erase_eval, unit, Pi.single_eq_of_ne h]

theorem erase_self (i : I) (x : Raw I F) :
    eraseRow i (LinearMap.proj i : Row I F) x i = 0 := by
  simp [erase_eval, unit]

structure Chart (I F : Type*) [Field F] [DecidableEq I] where
  deleted : Finset I
  X : Endo I F
  Y : Endo I F
  D : Endo I F
  free : ∀ i ∉ deleted, ∀ z, X z i = z i ∧ Y z i = 0 ∧ D z i = z i
  fixed : ∀ i ∈ deleted, (∀ z, X z i = 0) ∨ (∀ z, D z i = 0)

def Chart.solves (c : Chart I F) (e : Eqn I F) : Prop :=
  ∀ x y, e.1 (c.X x) + e.2 (c.Y x + c.D y) = 0

def Chart.identity : Chart I F where
  deleted := ∅
  X := LinearMap.id
  D := LinearMap.id
  Y := 0
  free := by simp
  fixed := by simp

def Chart.comp (a b : Chart I F) : Chart I F where
  deleted := a.deleted ∪ b.deleted
  X := a.X.comp b.X
  D := a.D.comp b.D
  Y := a.Y.comp b.X + a.D.comp b.Y
  free := by
    intro i h z
    simp only [Finset.mem_union, not_or] at h
    obtain ⟨hx, hy, hd⟩ := b.free i h.2 z
    simp [a.free i h.1, hx, hy, hd]
  fixed := by
    intro i h
    rcases Finset.mem_union.mp h with hi | hi
    · rcases a.fixed i hi with hx | hd
      · exact Or.inl fun z => hx _
      · exact Or.inr fun z => hd _
    · by_cases ha : i ∈ a.deleted
      · rcases a.fixed i ha with hx | hd
        · exact Or.inl fun z => hx _
        · exact Or.inr fun z => hd _
      · rcases b.fixed i hi with hx | hd
        · exact Or.inl fun z => (a.free i ha _).1.trans (hx z)
        · exact Or.inr fun z => (a.free i ha _).2.2.trans (hd z)

theorem Chart.comp_solves (a b : Chart I F) (e : Eqn I F) (he : a.solves e) :
    (a.comp b).solves e := by
  intro x y
  simpa [Chart.comp, add_assoc] using he (b.X x) (b.Y x + b.D y)

theorem single_chart (a b : Row I F) :
    ∃ c : Chart I F, c.deleted.card ≤ 1 ∧ c.solves (a,b) := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      exact ⟨Chart.identity, by simp [Chart.identity], by simp [Chart.solves]⟩
    obtain ⟨i, hi⟩ := exists_pivot a ha
    let c : Chart I F := {
      deleted := {i}, X := eraseRow i a, Y := 0, D := eraseRow i (LinearMap.proj i)
      free := by
        intro j hj z
        have hji : j ≠ i := by simpa using hj
        exact ⟨erase_else i j hji _ _, rfl, erase_else i j hji _ _⟩
      fixed := by
        intro j hj
        have : j = i := by simpa using hj
        subst j
        exact Or.inr (erase_self _) }
    refine ⟨c, by simp [c], ?_⟩
    intro x y
    simp [c, erase_ker i a hi]
  · obtain ⟨i, hi⟩ := exists_pivot b hb
    let P : Endo I F := eraseRow i (LinearMap.proj i)
    let Q : Endo I F := (a.comp P).smulRight (-(b (unit i))⁻¹ • unit i)
    let c : Chart I F := {
      deleted := {i}, X := P, D := eraseRow i b, Y := Q
      free := by
        intro j hj z
        have hji : j ≠ i := by simpa using hj
        refine ⟨erase_else i j hji _ _, ?_, erase_else i j hji _ _⟩
        simp [Q, unit, Pi.single_eq_of_ne hji]
      fixed := by
        intro j hj
        have : j = i := by simpa using hj
        subst j
        exact Or.inl (erase_self _) }
    refine ⟨c, by simp [c], ?_⟩
    intro x y
    change a (P x) + b (Q x + eraseRow i b y) = 0
    simp [Q, erase_ker i b hi, hi]

theorem raw_flat_chart (eqs : List (Eqn I F)) :
    ∃ c : Chart I F, c.deleted.card ≤ eqs.length ∧ ∀ e ∈ eqs, c.solves e := by
  induction eqs with
  | nil => exact ⟨Chart.identity, by simp [Chart.identity], by simp⟩
  | cons e es ih =>
    rcases ih with ⟨c, hc, hs⟩
    let a := e.1.comp c.X + e.2.comp c.Y
    let b := e.2.comp c.D
    obtain ⟨d, hd, hsol⟩ := single_chart a b
    refine ⟨c.comp d, ?_, ?_⟩
    · exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add hc hd)
    · intro u hu
      rcases List.mem_cons.mp hu with he | hj
      · subst u
        intro x y
        have H := hsol x y
        change a (d.X x) + b (d.Y x + d.D y) = 0 at H
        simpa [Chart.comp, a, b, add_assoc] using H
      · exact c.comp_solves d u (hs u hj)

#print axioms raw_flat_chart
end C04Geometry
