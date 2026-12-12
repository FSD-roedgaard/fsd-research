/-
Nested projection dilation and accumulated loss, Lean 4.19 + Std.
Use real inner products (the real parts for complex vectors).
All prefixes include an identity on untouched systems so that nesting
is stated on one common ambient space. Orthogonal projection existence
and the local operator inputs are mathematical hypotheses.
-/
import Std

namespace Rounding.Nesting

class Scalar (S : Type) [OfNat S 0] [Add S] [Sub S] [LE S] : Prop where
  addAssoc : ∀ a b c : S, a+b+c = a+(b+c)
  addComm : ∀ a b : S, a+b = b+a
  addZero : ∀ a : S, a+0 = a
  plusDiff : ∀ a b : S, b+(a-b) = a
  refl : ∀ a : S, a ≤ a
  trans : ∀ {a b c : S}, a ≤ b → b ≤ c → a ≤ c
  plus : ∀ {a b c d : S}, a ≤ b → c ≤ d → a+c ≤ b+d
  unplus : ∀ {a b c : S}, a+c ≤ b+c → a ≤ b

variable {S : Type} [OfNat S 0] [Add S] [Sub S] [LE S] [Scalar S]
open Scalar

/-- Sufficient inner-product laws. 'sep' expresses that ‖x-y‖²=0
    implies x=y. No coordinates or spectral theorem are assumed here. -/
structure Space (S : Type) [OfNat S 0] [Add S] [LE S] where
  V : Type
  ip : V → V → S
  nn : ∀ x, 0 ≤ ip x x
  sym : ∀ x y, ip x y = ip y x
  sep : ∀ x y, ip x x + ip y y = ip x y + ip y x → x = y

variable (H : Space S)
def mass (x : H.V) := H.ip x x

structure IsProj (P : H.V → H.V) : Prop where
  sa : ∀ x y, H.ip (P x) y = H.ip x (P y)
  idem : ∀ x, P (P x) = P x

def inside (Q P : H.V → H.V) := ∀ x, Q (P x) = P x

/-- A local orthogonal readout. V has a main amplitude K and the
    combined auxiliary amplitude r on an orthogonal subspace.
    X may already include entanglement with the test reference.
    All three spaces use real parts of inner products. -/
structure Dilation (P : H.V → H.V) where
  X : Space S
  Y : Space S
  blank : X.V → H.V
  K : X.V → X.V
  r : X.V → Y.V
  V : X.V → H.V
  orth : ∀ x y, H.ip (V x) (V y) = X.ip (K x) (K y) + Y.ip (r x) (r y)
  main : ∀ x y, H.ip (blank x) (V y) = X.ip x (K y)
  side : ∀ x y, Y.ip (r x) (r y) = X.ip x (K y) - X.ip (K x) (K y)
  fixed : ∀ x, P (V x) = V x
  rangeV : ∀ w, ∃ y, P w = V y

variable {P Q : H.V → H.V}

theorem agree (x y : H.V) (a : H.ip x x = H.ip y x) (b : H.ip x y = H.ip y y) :
    x = y := by
  apply H.sep
  rw [a, b, addComm]

omit [Sub S] [Scalar S] in
theorem first : IsProj H id := ⟨fun _ _ => rfl, fun _ => rfl⟩

omit [Sub S] [Scalar S] in
theorem overlap (p : IsProj H P) (ψ : H.V) :
    H.ip ψ (P ψ) = mass H (P ψ) := by
  unfold mass
  rw [p.sa, p.idem]

theorem absorb (q : IsProj H Q) (p : IsProj H P) (i : inside H Q P) (x : H.V) :
    P (Q x) = P x := by
  have eq (v : H.V) : H.ip (P (Q x)) v = H.ip (P x) v := by
    rw [p.sa, q.sa, i, p.sa]
  exact agree H _ _ (eq _) (eq _)

theorem gram (d : Dilation H P) (x y : d.X.V) :
    H.ip (d.V x) (d.V y) = H.ip (d.blank x) (d.V y) := by
  rw [d.orth, d.side, plusDiff, d.main]

theorem project (p : IsProj H P) (d : Dilation H P) (x : d.X.V) :
    P (d.blank x) = d.V x := by
  have eq (y : d.X.V) :
      H.ip (P (d.blank x)) (d.V y) = H.ip (d.V x) (d.V y) := by
    rw [p.sa, d.fixed, gram H d]
  apply agree H
  · obtain ⟨y, e⟩ := d.rangeV (d.blank x)
    exact Eq.mpr (congrArg (fun v => H.ip (P (d.blank x)) v = H.ip (d.V x) v) e) (eq y)
  · exact eq x

omit [Scalar S] in
theorem inclusion (d : Dilation H P) (h : ∀ x, Q (d.V x) = d.V x) :
    inside H Q P := by
  intro x
  obtain ⟨y, e⟩ := d.rangeV x
  rw [e, h]

theorem oneStep (q : IsProj H Q) (p : IsProj H P)
    (d : Dilation H P) (e : ∀ x, Q (d.V x) = d.V x)
    (ψ : H.V) (x : d.X.V) (input : Q ψ = d.blank x)
    (δ : S) (budget : mass H (Q ψ) ≤ mass d.X (d.K x) + δ) :
    P ψ = d.V x ∧ mass H (Q ψ) ≤ mass H (P ψ) + δ := by
  have emit : P ψ = d.V x := by
    rw [← absorb H q p (inclusion H d e) ψ, input, project H p d]
  refine ⟨emit, ?_⟩
  apply trans budget
  apply plus _ (refl _)
  rw [emit, mass, mass, d.orth]
  have a := plus (refl (d.X.ip (d.K x) (d.K x))) (d.Y.nn (d.r x))
  rw [addZero] at a
  exact a

/-- This version charges the surviving mass including the auxiliary branch.
    Its hypothesis can be met with the smaller dimension-dependent budget. -/
theorem oneStepExact (q : IsProj H Q) (p : IsProj H P)
    (d : Dilation H P) (e : ∀ x, Q (d.V x) = d.V x)
    (ψ : H.V) (x : d.X.V) (input : Q ψ = d.blank x)
    (δ : S) (budget : mass H (Q ψ) ≤ d.X.ip x (d.K x) + δ) :
    P ψ = d.V x ∧ mass H (Q ψ) ≤ mass H (P ψ) + δ := by
  have emit : P ψ = d.V x := by
    rw [← absorb H q p (inclusion H d e) ψ, input, project H p d]
  refine ⟨emit, ?_⟩
  rw [emit, show mass H (d.V x) = d.X.ip x (d.K x) by
    unfold mass; rw [gram H d, d.main]]
  exact budget

def total : List S → S
  | [] => 0
  | a :: t => a + total t

/-- The last stage is outermost. An index records the actual sequence
    of applications on ψ, distinct from the latest single projection. -/
inductive Chain (ψ : H.V) : List S → (H.V → H.V) → H.V → Prop
  | start : Chain ψ [] id ψ
  | next {ds : List S} {A B : H.V → H.V} {v : H.V} {δ : S}
      (pre : Chain ψ ds A v) (p : IsProj H B) (d : Dilation H B)
      (e : ∀ u, A (d.V u) = d.V u) (x : d.X.V) (input : v = d.blank x)
      (budget : mass H v ≤ d.X.ip x (d.K x) + δ) :
      Chain ψ (δ :: ds) B (B v)

theorem accumulate {ψ v : H.V} {ds : List S} (steps : Chain H ψ ds P v) :
    IsProj H P ∧ v = P ψ ∧ H.ip ψ v = mass H v ∧
    mass H ψ ≤ mass H v + total ds := by
  induction steps with
  | start =>
    refine ⟨first H, rfl, rfl, ?_⟩
    rw [total, addZero]
    exact refl _
  | @next ds A B w δ pre p d e x input budget ih =>
    obtain ⟨q, hw, _, loss⟩ := ih
    rw [hw] at input budget loss ⊢
    have t := oneStepExact H q p d e ψ x input δ budget
    have skip := absorb H q p (inclusion H d e) ψ
    refine ⟨p, skip, ?_, ?_⟩
    · rw [skip]; exact overlap H p _
    · rw [skip, total, ← addAssoc]
      exact trans loss (plus t.2 (refl _))

/-- Algebraic form of the loss budget e ≤ s. -/
theorem lossBound {ψ v : H.V} {ds : List S} (steps : Chain H ψ ds P v) :
    mass H ψ - mass H v ≤ total ds := by
  apply unplus (c := mass H v)
  rw [addComm, plusDiff, addComm]
  exact (accumulate H steps).2.2.2

end Rounding.Nesting

#print axioms Rounding.Nesting.agree
#print axioms Rounding.Nesting.first
#print axioms Rounding.Nesting.overlap
#print axioms Rounding.Nesting.absorb
#print axioms Rounding.Nesting.gram
#print axioms Rounding.Nesting.project
#print axioms Rounding.Nesting.inclusion
#print axioms Rounding.Nesting.oneStep
#print axioms Rounding.Nesting.oneStepExact
#print axioms Rounding.Nesting.accumulate
#print axioms Rounding.Nesting.lossBound
