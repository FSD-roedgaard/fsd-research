import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.BooleanAlgebra

/-! Binary AND circuits with a shared affine wire closure, and elimination
of a group of additional inputs by substitution. -/
namespace C07Elim
open Finset
open scoped Classical

abbrev Wire (X : Type) := X → Bool
def bx {X} (f g : Wire X) : Wire X := fun x => f x ^^ g x
def ba {X} (f g : Wire X) : Wire X := fun x => f x && g x
def zero {X} : Wire X := fun _ => false

structure Closed {X} (S : Wire X → Prop) : Prop where
  nil : S zero
  xor : ∀ {f g}, S f → S g → S (bx f g)

def adjoin {X} (S : Wire X → Prop) (w : Wire X) (f : Wire X) : Prop :=
  S f ∨ ∃ g, S g ∧ f = bx g w

inductive Run {X} : (Wire X → Prop) → ℕ → (Wire X → Prop) → Prop
  | nil (S) : Run S 0 S
  | next {S T k} {a b : Wire X} : S a → S b → Run (adjoin S (ba a b)) k T → Run S (k+1) T

variable {ι X O : Type}

structure Lin (l : Wire (Wire ι)) : Prop where
  nil : l zero = false
  xor : ∀ s t, l (bx s t) = (l s ^^ l t)

def Lift (V : Wire X → Prop) (f : Wire (X × Wire ι)) : Prop :=
  ∃ u l, V u ∧ Lin l ∧ ∀ x y, f (x,y) = (u x ^^ l y)

def Uses (F : O → Wire (X × Wire ι)) : Prop :=
  ∀ (H : X → Wire ι) (s : Wire ι),
    (∀ o, ∃ b : Bool, ∀ x, F o (x,bx (H x) s) = (F o (x,H x) ^^ b)) → s = zero

def Coords (V : Wire X → Prop) (H : X → Wire ι) : Prop :=
  ∀ i, V (fun x => H x i)

noncomputable def dot [Fintype ι] (x y : Wire ι) : Bool :=
  (Finset.univ : Finset ι).toList.foldr (fun i a => ((x i && y i) ^^ a)) false

noncomputable def ip [Fintype ι] (h : Wire (Wire ι)) : Wire (Wire ι × Wire ι) :=
  fun p => h p.1 ^^ dot p.1 p.2

theorem exchange (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem adjoinClosed {V : Wire X → Prop} (cv : Closed V) (w) : Closed (adjoin V w) := by
  refine ⟨Or.inl cv.nil, ?_⟩
  rintro f g (hf | ⟨u,hu,rfl⟩) (hg | ⟨v,hv,rfl⟩)
  · exact Or.inl (cv.xor hf hg)
  · refine Or.inr ⟨_, cv.xor hf hv, ?_⟩
    funext x; simp only [bx, Bool.xor_assoc]
  · refine Or.inr ⟨_, cv.xor hu hg, ?_⟩
    funext x; simp only [bx,Bool.xor_assoc]; rw [Bool.xor_comm (w x)]
  · have e : bx (bx u w) (bx v w) = bx u v := by
      funext x; simp only [bx]; rw [exchange,Bool.xor_self,Bool.xor_false]
    rw [e]
    exact Or.inl (cv.xor hu hv)

theorem runClosed {V W : Wire X → Prop} {k} (r : Run V k W) (cv : Closed V) : Closed W := by
  induction r with
  | nil => exact cv
  | next _ _ _ ih => exact ih (adjoinClosed cv _)

end C07Elim
