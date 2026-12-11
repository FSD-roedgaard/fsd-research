import ResidualBase
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace C03PolarSamples
open C01 C03FiveFormal C03Residual
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 16384
abbrev F := ZMod 2
abbrev I := Fin 11
abbrev Row := I → I → Bool

def b (v : Bool) : F := if v then 1 else 0
@[simp] theorem b_xor (u v : Bool) : b (u ^^ v) = b u + b v := by cases u <;> cases v <;> decide
@[simp] theorem b_and (u v : Bool) : b (u && v) = b u * b v := by cases u <;> cases v <;> decide

def av : (n : Nat) → Cube (n+1) → Fin (n+1) → F
  | 0,a,_ => b a.1
  | n+1,a,i => Fin.cases (b a.1) (av n a.2) i

def atom (n z i : Nat) : Bool := if i = n then true else z.testBit i

theorem ev (n : Nat) (a : Cube (n+1)) (z : Nat) :
    b (ae n a z) = ∑ i, av n a i * b (atom n z i.val) := by
  induction n generalizing z with
  | zero => simp [Fin.sum_univ_one, ae,av,atom,b]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [ae,b_xor,b_and,ih,av,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ]
    simp [atom,Nat.testBit_div_two]

def xx (z : Nat) : Row := fun i j => atom 10 z i.val && atom 10 z j.val

def rx (r s : Row) : Row := fun i j => r i j ^^ s i j

def value (a b' c d f : Cube 11) (r : Row) : F :=
  (∑ i, ∑ j, b (r i j) * (av 10 a j * av 10 b' i + av 10 c j * av 10 d i)) +
  ∑ i, b (r i 10) * av 10 f i

theorem at_point (a b' c d f : Cube 11) (z : Nat) :
    value a b' c d f (xx z) =
      b (((ae 10 a z && ae 10 b' z) ^^ (ae 10 c z && ae 10 d z)) ^^ ae 10 f z) := by
  simp only [value,xx,b_xor,b_and,ev,Finset.sum_mul,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show atom 10 z (10 : I).val = true by rfl]
  simp only [show b true = 1 by rfl,mul_one]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · ring

theorem additive (a b' c d f : Cube 11) (r s : Row) :
    value a b' c d f (rx r s) = value a b' c d f r + value a b' c d f s := by
  simp only [value,rx,b_xor,add_mul,Finset.sum_add_distrib]
  ring

def rows : List Nat → Row
  | [] => fun _ _ => false
  | z::zs => rx (xx z) (rows zs)

def outputs (q : Nat) : List Nat → Bool
  | [] => false
  | z::zs => target q z ^^ outputs q zs

theorem sample {w s e q} (a b' c d f : Cube 11)
    (h : TwoRaw w s e q a b' c d f) (zs : List Nat)
    (ok : ∀ z ∈ zs, z < 1024 ∧ level w s e z = true) :
    value a b' c d f (rows zs) = b (outputs q zs) := by
  induction zs with
  | nil => simp [rows,value,b,outputs]
  | cons z zs ih =>
    rw [rows,additive,at_point,outputs,b_xor,ih (fun t ht => ok _ (List.mem_cons_of_mem _ ht))]
    have hz := h ⟨z,ok _ List.mem_cons_self⟩
    simpa only [b_xor] using congrArg (fun v => b v + b (outputs q zs)) hz.symm

def edge (i j : I) : Row := fun k l => (k == i && l == j) ^^ (k == j && l == i)

def wedge (a b' : Cube 11) (i j : I) : F :=
  av 10 a i * av 10 b' j + av 10 a j * av 10 b' i

theorem beq_bit (k i : I) : b (k == i) = if k = i then 1 else 0 := by
  by_cases h : k = i <;> simp [h,b]

theorem at_edge (a b' c d f : Cube 11) (i j : I) (hi : i ≠ 10) (hj : j ≠ 10) :
    value a b' c d f (edge i j) = wedge a b' i j + wedge c d i j := by
  simp only [value,edge,b_xor,b_and,beq_bit,add_mul,Finset.sum_add_distrib,wedge]
  simp [Ne.symm hi, Ne.symm hj, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
  ring
def rel (w : Nat) (i j : I) : Bool :=
  decide (i < j ∧ j.val < 10 ∧ (2 < w ∨ (2 ≤ i.val % 5 ∧ 2 ≤ j.val % 5)))

def peg (w : Nat) (i j : I) : Bool :=
  decide (2 < w ∧ j.val = i.val+5 ∧ i.val < w)

def diagBit (q : Nat) (i j : I) : Bool :=
  decide (j.val = i.val+5 ∧ i.val < 5 ∧ q.testBit i.val = true)

def baseRow (w : Nat) (i j : I) : Row :=
  if peg w i j then rx (edge i j) (edge 0 5) else edge i j

structure Certificate (w s : Nat) (e : Bool) (q : Nat) where
  picks : I → I → List Nat
  levelOK : ∀ i j, ∀ z ∈ picks i j, z < 1024 ∧ level w s e z = true
  rowOK : ∀ i j, rel w i j = true → ∀ k l,
    rows (picks i j) k l = baseRow w i j k l
  valueOK : ∀ i j, rel w i j = true →
    outputs q (picks i j) = (diagBit q i j ^^ (peg w i j && diagBit q 0 5))

end C03PolarSamples
