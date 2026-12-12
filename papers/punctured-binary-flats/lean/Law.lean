import Entropy
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/- Finite weighted laws as functionals. "swap" is just finite summation:
   finite expectations commute with every algebraically linear functional.
   fromList below derives all laws from a normalized positive weighted list. -/
namespace Flats
open CubeEntropy
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω I α β δ : Type}

instance : RankOrder K where
  assoc := add_assoc
  comm := add_comm
  refl := le_refl
  trans := le_trans
  add := add_le_add
  cancel := le_of_add_le_add_left

structure Lin (m : (Ω → K) → K) : Prop where
  plus : ∀ f g, m (fun x => f x + g x) = m f + m g
  times : ∀ f a, m (fun x => f x * a) = m f * a
  zero : m (fun _ => 0) = 0

structure Law (Ω K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  ev : (Ω → K) → K
  lin : Lin ev
  one : ev (fun _ => 1) = 1
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → ev f ≤ ev g
  pos : ∀ {f} x, (∀ y, 0 ≤ f y) → 0 < f x → 0 < ev f
  swap : ∀ {I : Type} (n : (I → K) → K), Lin n → ∀ F : Ω → I → K,
    ev (fun x => n (F x)) = n (fun y => ev (fun x => F x y))

def weigh (w : Ω → K) : List Ω → (Ω → K) → K
  | [], _ => 0
  | x :: xs, f => f x * w x + weigh w xs f

variable (w : Ω → K) (xs : List Ω)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weigh_lin : Lin (weigh w xs) := by
  induction xs with
  | nil => exact ⟨fun _ _ => (zero_add _).symm, fun _ _ => (zero_mul _).symm, rfl⟩
  | cons x xs ih =>
    constructor
    · intro f g
      simp only [weigh, add_mul, ih.plus]
      ac_rfl
    · intro f a
      simp only [weigh, add_mul, ih.times]
      ac_rfl
    · simp [weigh, ih.zero]

theorem weigh_mono (pos : ∀ x, 0 < w x) {f g : Ω → K} (h : ∀ x, f x ≤ g x) :
    weigh w xs f ≤ weigh w xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih => exact add_le_add (mul_le_mul_of_nonneg_right (h x) (pos x).le) ih

theorem weigh_pos (pos : ∀ x, 0 < w x) {f : Ω → K} (x : Ω) (hx : x ∈ xs)
    (h : ∀ y, 0 ≤ f y) (hp : 0 < f x) : 0 < weigh w xs f := by
  induction xs with
  | nil => simp at hx
  | cons z xs ih =>
    rw [weigh]
    rcases List.mem_cons.mp hx with rfl|hmem
    · have hl := weigh_mono w xs pos (f:=fun _ => 0) h
      rw [(weigh_lin w xs).zero] at hl
      exact add_pos_of_pos_of_nonneg (mul_pos hp (pos _)) hl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (h z) (pos z).le) (ih hmem)

def fromList (pos : ∀ x, 0 < w x) (full : ∀ x, x ∈ xs)
    (norm : weigh w xs (fun _ => 1) = 1) : Law Ω K where
  ev := weigh w xs
  lin := weigh_lin w xs
  one := norm
  mono := fun h => weigh_mono w xs pos h
  pos := fun x => weigh_pos w xs pos x (full x)
  swap := by
    intro I n ln F
    clear full norm
    induction xs with
    | nil => exact ln.zero.symm
    | cons z xs ih =>
      simp only [weigh, ln.plus, ln.times, ih]

namespace Law
variable (p : Law Ω K)
theorem const (a : K) : p.ev (fun _ => a) = a := by
  have h := p.lin.times (fun _ => 1) a
  simpa only [p.one, one_mul] using h

theorem diff (f g : Ω → K) : p.ev (fun x => f x - g x) = p.ev f - p.ev g := by
  apply eq_sub_of_add_eq
  rw [← p.lin.plus]
  simp

theorem nonneg {f : Ω → K} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.ev f := by
  rw [← p.lin.zero]
  exact p.mono h

def hit (A : Ω → α) (u v : Ω) : K := if A v = A u then 1 else 0
def mass (A : Ω → α) (u : Ω) := p.ev (hit A u)
theorem mpos (A : Ω → α) (u : Ω) : 0 < p.mass A u := by
  apply p.pos u
  · intro y
    simp only [hit]
    split <;> simp
  · simp [hit]

theorem mcongr (A : Ω → α) {x y : Ω} (h : A x = A y) : p.mass A x = p.mass A y := by
  unfold mass
  apply congrArg p.ev
  funext v
  simp [hit,h]

theorem mle {A : Ω → α} {B : Ω → β} (h : Determines A B) (x : Ω) :
    p.mass A x ≤ p.mass B x := by
  apply p.mono
  intro y
  by_cases e : A y = A x
  · simp [hit,e,h _ _ e]
  · simp only [hit,if_neg e]
    split <;> simp

end Law
end
end Flats
