import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Sparse spectra of straight-line Boolean circuits on the full independent input cube.
Both stored and raw input bits are independent coordinates in these definitions. -/
namespace Capacity
open Finset
open scoped Classical
noncomputable section
variable {Z I : Type} [Fintype Z] [Fintype I]

theorem sumOfDiv {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) :
    (∑ i, f i / c) = (∑ i, f i) / c := by simp only [div_eq_mul_inv, sum_mul]

def sign (a : Bool) : ℝ := if a then -1 else 1

def avg (f : Z → ℝ) : ℝ := (∑ x, f x) / Fintype.card Z

def hat (H : I → Z → ℝ) (f : Z → Bool) (i : I) :=
  avg fun z => H i z * sign (f z)

structure Basis (H : I → Z → ℝ) : Prop where
  row : ∀ i j, avg (fun z => H i z * H j z) = if i = j then 1 else 0
  col : ∀ x y, (∑ i, H i x * H i y) = if x = y then (Fintype.card Z : ℝ) else 0

theorem invert [Nonempty Z] {H : I → Z → ℝ} (B : Basis H) (f : Z → Bool) (x : Z) :
    (∑ i, hat H f i * H i x) = sign (f x) := by
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := Z))
  simp only [hat,avg,div_mul_eq_mul_div,sumOfDiv,sum_mul,mul_right_comm (H _ _) (sign _)]
  rw [sum_comm]
  simp [←sum_mul,B.col,hn]

theorem parseval [Nonempty Z] {H : I → Z → ℝ} (B : Basis H) (f : Z → Bool) :
    (∑ i, (hat H f i)^2) = 1 := by
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := Z))
  calc
    _ = avg (fun z => (∑ i, hat H f i * H i z) * sign (f z)) := by
      unfold avg
      simp only [sum_mul,mul_assoc, sq]
      rw [sum_comm]
      simp only [←mul_sum,sumOfDiv,hat,avg,mul_div_assoc']
    _ = 1 := by
      have sg (z : Z) : sign (f z) * sign (f z) = 1 := by cases f z <;> simp [sign]
      simp [invert B,sg,avg,hn]

def xor (f g : Z → Bool) : Z → Bool := fun z => f z ^^ g z
def andGate (f g : Z → Bool) : Z → Bool := fun z => f z && g z
def Closed (S : (Z → Bool) → Prop) : Prop := ∀ {f g}, S f → S g → S (xor f g)
def addWire (S : (Z → Bool) → Prop) (w f : Z → Bool) : Prop :=
  S f ∨ ∃ g, S g ∧ f = xor g w

omit [Fintype Z] in
theorem closedAdd {S : (Z → Bool) → Prop} (cl : Closed S) (w : Z → Bool) :
    Closed (addWire S w) := by
  rintro f g (hf | ⟨f,hf,rfl⟩) (hg | ⟨g,hg,rfl⟩)
  · exact Or.inl (cl hf hg)
  · exact Or.inr ⟨_,cl hf hg, by funext z; simp [xor,Bool.xor_assoc]⟩
  · refine Or.inr ⟨_,cl hf hg, ?_⟩
    funext z; simp only [xor]; cases f z <;> cases g z <;> cases w z <;> rfl
  · left
    convert cl hf hg using 1
    funext z; simp only [xor]; cases f z <;> cases g z <;> cases w z <;> rfl

inductive Program : ((Z → Bool) → Prop) → ℕ → (Z → Bool) → Prop
  | done {S f} (hf : S f) : Program S 0 f
  | gate {S a b k f} (ha : S a) (hb : S b)
      (tail : Program (addWire S (andGate a b)) k f) : Program S (k+1) f

def support (H : I → Z → ℝ) (f : Z → Bool) := univ.filter fun i => hat H f i ≠ 0

omit [Fintype I] in
theorem gateIdentity (H : I → Z → ℝ) (f a b : Z → Bool) (i : I) :
    2 * hat H (xor f (andGate a b)) i =
      hat H f i + hat H (xor f a) i + hat H (xor f b) i - hat H (xor (xor f a) b) i := by
  simp only [hat,avg,←mul_div_assoc,←add_div,←sub_div,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply congrArg (fun x : ℝ => x / (Fintype.card Z : ℝ))
  apply sum_congr rfl
  intro z _
  simp only [xor,andGate]
  cases f z <;> cases a z <;> cases b z <;> simp [sign] <;> ring

theorem sparseRun (H : I → Z → ℝ) {S : (Z → Bool) → Prop} {k : ℕ} {f}
    (P : Program S k f) (cl : Closed S) (n : ℕ) (base : ∀ g, S g → (support H g).card ≤ n) :
    (support H f).card ≤ n * 4^k := by
  induction P generalizing n with
  | done hf => simpa using base _ hf
  | @gate S a b k f ha hb tail ih =>
    have L : ∀ g, addWire S (andGate a b) g → (support H g).card ≤ n*4 := by
      rintro g (hg|⟨v,hv,rfl⟩)
      · have := base g hg; omega
      let A := support H v
      let B := support H (xor v a)
      let D := support H (xor v b)
      let E := support H (xor (xor v a) b)
      have sub : support H (xor v (andGate a b)) ⊆ (A ∪ B) ∪ (D ∪ E) := by
        intro i hi
        have eqn := gateIdentity H v a b i
        simp only [A,B,D,E,support,mem_union,mem_filter,mem_univ,true_and,ne_eq] at hi ⊢
        by_contra h
        simp only [not_or,not_not] at h
        exact hi (by linarith [h.1.1,h.1.2,h.2.1,h.2.2])
      have lA : A.card ≤ n := base v hv
      have lB : B.card ≤ n := base _ (cl hv ha)
      have lD : D.card ≤ n := base _ (cl hv hb)
      have lE : E.card ≤ n := base _ (cl (cl hv ha) hb)
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        ((Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans (by omega)))
    exact (ih (closedAdd cl _) _ L).trans (by rw [pow_succ]; exact le_of_eq (by ring))

def affine (H : I → Z → ℝ) (f : Z → Bool) : Prop :=
  ∃ (i : I) (d : ℝ), ∀ z, sign (f z) = d * H i z

theorem sparse {H : I → Z → ℝ} (B : Basis H) (cl : Closed (affine H))
    {k : ℕ} {f : Z → Bool} (P : Program (affine H) k f) :
    (support H f).card ≤ 4^k := by
  suffices h : (support H f).card ≤ 1*4^k by simpa using h
  apply sparseRun H P cl
  rintro g ⟨j,d,hg⟩
  have sub : support H g ⊆ {j} := by
    intro i hi
    simp only [support,mem_filter,mem_univ,true_and,ne_eq] at hi
    rw [mem_singleton]
    by_contra h
    have b := B.row i j
    simp only [if_neg h,avg] at b
    apply hi
    change (∑ z, H i z * sign (g z)) / (Fintype.card Z : ℝ) = 0
    simp_rw [hg,mul_left_comm (H i _) d,←mul_sum,mul_div_assoc,b,mul_zero]
  exact (card_le_card sub).trans (by simp)

#print axioms invert
#print axioms parseval
#print axioms sparse
end
end Capacity
