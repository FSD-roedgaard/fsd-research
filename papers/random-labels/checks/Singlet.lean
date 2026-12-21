import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Two overlapping singlet projections. Real quadratures of amplitudes
suffice because the projections are real. A complex density matrix is
handled on paper by summing its unnormalized pure components, treating
the real and imaginary parts separately. All displayed amplitudes are
unnormalized. The coefficients of outer products incorporate the norms.
-/
noncomputable section
namespace LabelChecks.Singlet
open Finset

abbrev Wave := Bool → Bool → Bool → ℝ
abbrev Pair := Bool → Bool → Bool → Bool → ℝ

def norm2 (x : Wave) : ℝ :=
  x false false false ^ 2 + x false false true ^ 2 +
  x false true false ^ 2 + x false true true ^ 2 +
  x true false false ^ 2 + x true false true ^ 2 +
  x true true false ^ 2 + x true true true ^ 2

def ab (x : Wave) : ℝ :=
  ((x false true false - x true false false)^2 +
   (x false true true - x true false true)^2)/2

def ac (x : Wave) : ℝ :=
  ((x false false true - x true false false)^2 +
   (x false true true - x true true false)^2)/2

theorem residual (a b c : ℝ) :
    3*(a^2+b^2+c^2) - ((a-c)^2+(b-c)^2) = (a+b+c)^2+(a-b)^2 := by
  ring

theorem overlap_bound (x : Wave) : (ab x + ac x)/2 ≤ 3/4 * norm2 x := by
  have triple (a b c : ℝ) : (a-c)^2 + (b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
    linarith [residual a b c, sq_nonneg (a+b+c), sq_nonneg (a-b)]
  unfold ab ac norm2
  linarith [triple (x false true false) (x false false true) (x true false false),
    triple (x true false true) (x true true false) (x false true true),
    sq_nonneg (x false false false), sq_nonneg (x true true true)]

theorem sum_bound {I : Type} [Fintype I] (x : I → Wave) :
    (∑ i, (ab (x i) + ac (x i))/2) ≤ 3/4 * ∑ i, norm2 (x i) := by
  rw [mul_sum]
  exact sum_le_sum (fun i _ => overlap_bound (x i))

def wave (z : ℝ) : Wave
  | false, false, true => 1
  | false, true, false => 1
  | true, false, false => z
  | _, _, _ => 0

def zeros : Wave
  | false, false, false => 1
  | _, _, _ => 0

def flip (x : Wave) : Wave := fun a b c => x (!a) (!b) (!c)
def sym (x : Wave) : Prop := ∀ a b c, x a b c = x a c b

theorem symmetry (z : ℝ) :
    sym (wave z) ∧ sym (flip (wave z)) ∧ sym zeros ∧ sym (flip zeros) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b c <;> cases a <;> cases b <;> cases c <;> rfl

theorem endpoint_norms :
    (norm2 (wave (-2)) + norm2 (flip (wave (-2))))/12 = 1 ∧
    (norm2 (wave 1) + norm2 (flip (wave 1)))/12 +
    (norm2 zeros + norm2 (flip zeros))/4 = 1 := by
  norm_num [norm2,wave,flip,zeros]

def trC (x : Wave) : Pair := fun a b a' b' =>
  x a b false * x a' b' false + x a b true * x a' b' true

def trB (x : Wave) : Pair := fun a c a' c' =>
  x a false c * x a' false c' + x a true c * x a' true c'

theorem equal_reductions {x : Wave} (hs : sym x) : trB x = trC x := by
  funext a b c d
  unfold trB trC
  rw [hs a false b, hs c false d, hs a true b, hs c true d]

def sing : Bool → Bool → ℝ
  | false, true => 1
  | true, false => -1
  | _, _ => 0

def sector (p : ℝ) : Pair := fun a b c d =>
  let P := sing a b * sing c d / 2
  let Id : ℝ := if a = c ∧ b = d then 1 else 0
  p*P + (1-p)*(Id-P)/3

def paired (x : Wave) (w : ℝ) : Pair := fun a b c d =>
  (trC x a b c d + trC (flip x) a b c d)/w

theorem cap_attained : paired (wave (-2)) 12 = sector (3/4) := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [sector, sing, paired, trC, wave, flip]

theorem zero_attained :
    (fun a b c d => paired (wave 1) 12 a b c d + paired zeros 4 a b c d) =
    sector 0 := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [sector, sing, paired, trC, wave, flip, zeros]

theorem sector_value (p : ℝ) :
    (sector p false true false true + sector p true false true false -
    sector p true false false true - sector p false true true false)/2 = p := by
  norm_num [sector,sing]
  ring
end LabelChecks.Singlet
#print axioms LabelChecks.Singlet.residual
#print axioms LabelChecks.Singlet.overlap_bound
#print axioms LabelChecks.Singlet.sum_bound
#print axioms LabelChecks.Singlet.symmetry
#print axioms LabelChecks.Singlet.endpoint_norms
#print axioms LabelChecks.Singlet.equal_reductions
#print axioms LabelChecks.Singlet.cap_attained
#print axioms LabelChecks.Singlet.zero_attained
#print axioms LabelChecks.Singlet.sector_value
