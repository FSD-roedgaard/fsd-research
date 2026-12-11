import Mathlib.Data.Nat.Factorial.Basic

namespace Plurality.RobustWitness

def c (n k : Nat) := if k > n then 0 else n.factorial / (k.factorial * (n-k).factorial)

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  weight : Nat
deriving Repr

def splits (k : Nat) (w : Nat → Nat → Nat → Nat) : List Counts :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (k-a+1)).map fun b => ⟨a,b,k-a-b,w a b (k-a-b)⟩

def inside (k : Nat) : List Counts :=
  splits k fun i j z =>
    6160*c 7 i*c 5 j*c 4 z + 43071*c 8 i*c 4 j*c 4 z + 584*c 9 i*c 4 j*c 3 z

def outside (k : Nat) : List Counts :=
  splits k fun i j _ => c k i * c (k-i) j

def scoreNum (k a : Nat) : Nat :=
  let ys := outside (k-a)
  ((inside a).map fun x => x.weight *
    (ys.map fun y => y.weight * (k-max (x.a+y.a) (max (x.b+y.b) (x.c+y.c)))).sum).sum

def scoreDen (k a : Nat) : Nat := 49815*(k-1)*c 16 a*3^(k-a)

def pass (k a : Nat) : Bool := 81*scoreNum k a ≥ 44*scoreDen k a

def check (k : Nat) : Bool := (List.range (k+1)).all (pass k)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

theorem allSmall : ((List.range 14).map (·+2)).all check = true := by decide +kernel

theorem designatedScore : 18225*scoreNum 16 16 = 9856*scoreDen 16 16 := by decide +kernel

#print axioms allSmall
#print axioms designatedScore

end Plurality.RobustWitness
