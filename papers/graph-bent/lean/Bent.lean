import GateElimination
import Mathlib.Data.ZMod.Basic

/-! Integer Walsh coefficients (unnormalized, with the physical raw
    coordinates) of the Maiorana--McFarland family with identity permutation. -/
namespace C07Elim
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

def phase (b : Bool) : ℤ := if b then -1 else 1

noncomputable def walsh (f : Wire (Wire ι × Wire ι)) (a b : Wire ι) : ℤ :=
  ∑ x : Wire ι, ∑ y : Wire ι, phase (f (x,y) ^^ dot a x ^^ dot b y)

def Bent (f : Wire (Wire ι × Wire ι)) : Prop :=
  ∀ a b : Wire ι, (walsh f a b).natAbs = 2 ^ Fintype.card ι

theorem dot_comm (x y : Wire ι) : dot x y = dot y x := by
  unfold dot
  induction (univ : Finset ι).toList with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,List.foldr_cons,ih,Bool.and_comm]

private theorem flip (u v w a b : Bool) (h : a ≠ b) :
    phase (u ^^ (v ^^ a) ^^ (w ^^ b)) = -phase (u ^^ v ^^ w) := by
  cases a <;> cases b <;> try contradiction
  all_goals cases u <;> cases v <;> cases w <;> rfl

private theorem cancel (x b : Wire ι) (hx : x ≠ b) (u : Bool) :
    (∑ y : Wire ι, phase (u ^^ dot x y ^^ dot b y)) = 0 := by
  obtain ⟨i,h⟩ : ∃ i, x i ≠ b i := by
    by_contra bad
    exact hx (funext fun i => by_contra fun hi => bad ⟨i,hi⟩)
  let bit := unitAt i
  have invol (y : Wire ι) : bx (bx y bit) bit = y := by
    funext j; simp [bx,Bool.xor_assoc]
  let e : Wire ι ≃ Wire ι := ⟨fun y => bx y bit,fun y => bx y bit,invol,invol⟩
  let f (y : Wire ι) := phase (u ^^ dot x y ^^ dot b y)
  have opp (y : Wire ι) : f (e y) = -f y := by
    change phase (u ^^ dot x (bx y (unitAt i)) ^^ dot b (bx y (unitAt i))) = _
    rw [(dot_linear x).xor,(dot_linear b).xor,dot_comm x (unitAt i),dot_unit,
      dot_comm b (unitAt i),dot_unit]
    exact flip _ _ _ _ _ h
  have sum := e.sum_comp f
  simp only [opp,sum_neg_distrib] at sum
  change (∑ y, f y) = 0
  omega

/-- The surviving signed term of every Walsh coefficient is explicit. -/
theorem walsh_ip (h : Wire (Wire ι)) (a b : Wire ι) :
    walsh (ip h) a b = ((2 ^ Fintype.card ι : ℕ) : ℤ) * phase (h b ^^ dot a b) := by
  unfold walsh
  rw [sum_eq_single b]
  · have e (y : Wire ι) : (ip h (b,y) ^^ dot a b ^^ dot b y) = (h b ^^ dot a b) := by
      unfold ip
      rw [Bool.xor_assoc,exchange]
      simp
    simp only [e,sum_const,card_univ]
    simp [Wire,Fintype.card_pi,nsmul_eq_mul]
  · intro x _ hx
    have e (y : Wire ι) : (ip h (x,y) ^^ dot a x ^^ dot b y) =
        (h x ^^ dot a x ^^ dot x y ^^ dot b y) := by
      unfold ip
      rw [Bool.xor_assoc (h x) (dot x y),Bool.xor_comm (dot x y),← Bool.xor_assoc (h x)]
    simp only [e]
    exact cancel x b hx _
  · simp

theorem bent_ip (h : Wire (Wire ι)) : Bent (ip h) := by
  intro a b
  rw [walsh_ip]
  cases h b ^^ dot a b <;> simp only [phase,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg,Int.natAbs_neg,Int.natAbs_natCast]

#print axioms walsh_ip
#print axioms bent_ip
end C07Elim
