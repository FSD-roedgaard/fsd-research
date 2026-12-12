/-
Finite word and counting steps of the reference-change argument.
A retained item can itself be a whole block. An extra item records
a transition placed on the right after conjugation. The erased list
keeps just the extra values and the positions of retained items.
-/
import Std

namespace Frames

structure Laws (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  invLeft : ∀ x, mul (inv x) x = one
  unitLeft : ∀ x, mul one x = x
  unitRight : ∀ x, mul x one = x

variable {G : Type} (A : Laws G)

inductive Item (G : Type) where
  | keep : G → Item G
  | extra : G → Item G

open Item
def erase : List (Item G) → List (Option G)
  | [] => []
  | keep _ :: l => none :: erase l
  | extra x :: l => some x :: erase l

def retained : List (Item G) → List G
  | [] => []
  | keep x :: l => x :: retained l
  | extra _ :: l => retained l

def controls (g : G) : List (Option G) → List G
  | [] => []
  | none :: l => g :: controls g l
  | some h :: l => controls (A.mul g h) l

def suffix (g : G) : List (Option G) → G
  | [] => g
  | none :: l => suffix g l
  | some h :: l => suffix (A.mul g h) l

def conj (g x : G) : G := A.mul (A.mul g x) (A.inv g)

def shifted (g : G) : List (Item G) → List G
  | [] => []
  | keep x :: l => conj A g x :: shifted g l
  | extra x :: l => shifted (A.mul g x) l

def original : List (Item G) → G
  | [] => A.one
  | keep x :: l => A.mul x (original l)
  | extra x :: l => A.mul x (original l)

def prod : List G → G
  | [] => A.one
  | x :: l => A.mul x (prod l)

theorem move_right (g x y : G) :
    A.mul (conj A g x) (A.mul g y) = A.mul g (A.mul x y) := by
  unfold conj
  rw [A.assoc, ← A.assoc (A.inv g) g y, A.invLeft, A.unitLeft, A.assoc]

theorem block_product (g x y : G) :
    A.mul (conj A g x) (conj A g y) = conj A g (A.mul x y) := by
  unfold conj
  rw [← A.assoc, A.assoc (A.mul g x), ← A.assoc (A.inv g) g y,
      A.invLeft, A.unitLeft, A.assoc g x y]

theorem reorder (l : List (Item G)) (g : G) :
    A.mul (prod A (shifted A g l)) (suffix A g (erase l)) =
    A.mul g (original A l) := by
  induction l generalizing g with
  | nil => simp only [shifted, prod, suffix, erase, original, A.unitLeft, A.unitRight]
  | cons h l ih =>
    cases h with
    | keep x =>
      simp only [shifted, prod, suffix, erase, original]
      rw [A.assoc, ih g, move_right]
    | extra x =>
      simp only [shifted, prod, suffix, erase, original]
      rw [ih (A.mul g x), A.assoc]

theorem exact_word (l : List (Item G)) :
    A.mul (prod A (shifted A A.one l)) (suffix A A.one (erase l)) = original A l := by
  rw [reorder, A.unitLeft]

theorem control_count (l : List (Item G)) (g : G) :
    (controls A g (erase l)).length = (retained l).length := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih =>
    cases h <;> simp only [controls, retained, erase, List.length_cons, ih]

theorem fixed_conjugators (l : List (Item G)) (g : G) :
    shifted A g l =
      List.zipWith (conj A) (controls A g (erase l)) (retained l) := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih =>
    cases h <;> simp only [shifted, controls, erase, retained, List.zipWith, ih]

theorem support (S : G → Prop) (stable : ∀ g x, S x → S (conj A g x))
    (l : List (Item G)) (g : G) (hl : ∀ x ∈ retained l, S x) :
    ∀ y ∈ shifted A g l, S y := by
  induction l generalizing g with
  | nil => simp [shifted]
  | cons h l ih =>
    cases h with
    | extra x => exact ih (A.mul g x) hl
    | keep x =>
      simp only [retained, List.forall_mem_cons] at hl
      simp only [shifted, List.forall_mem_cons]
      exact ⟨stable g x hl.1, ih g hl.2⟩

theorem power_cap (a M k : Nat) (hm : a ≤ M) : a^(k+1) ≤ a*M^k := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left hm k)

theorem collisions (counts : List Nat) (M k : Nat) (bound : ∀ x ∈ counts, x ≤ M) :
    (counts.map (fun a => a^(k+1))).sum ≤ counts.sum * M^k := by
  induction counts with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at bound
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (power_cap a M k bound.1) (ih bound.2)

#print axioms move_right
#print axioms block_product
#print axioms reorder
#print axioms exact_word
#print axioms control_count
#print axioms fixed_conjugators
#print axioms support
#print axioms power_cap
#print axioms collisions
end Frames

