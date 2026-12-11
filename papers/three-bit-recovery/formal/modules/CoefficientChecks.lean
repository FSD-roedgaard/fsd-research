import QuadraticScalar
import FreeOperators
namespace Recovery.CoeffKernel
open Recovery.Quadratic

abbrev Sparse := List (Nat × ZPair)
abbrev Rows := Array (Array ZPair)
def zsum (f : α → ZPair) (v : List α) : ZPair := v.foldl (fun s x => plus s (f x)) (0,0)
def ge (g : Rows) (i j : Nat) : ZPair := (g[min i j]!)[max i j - min i j]!
def inner (d : Nat) (g : Rows) (i : Nat) (col : Sparse) : ZPair :=
  zsum (fun a => times d (ge g i a.1) a.2) col
def outer (d : Nat) (v : Array ZPair) (col : Sparse) : ZPair :=
  zsum (fun a => times d v[a.1]! a.2) col
def reduced (u v : List Nat) := Recovery.reduceWord (u.reverse++v)
def basic (h : Rows) (fiber : List (Nat×Nat)) : ZPair :=
  zsum (fun a => (h[a.1]!)[a.2]!) fiber
def timesInt (a:ℤ) (p:ZPair) : ZPair := (a*p.1,a*p.2)
def target (endpoint : Bool) (n : Nat) : ZPair :=
  if n=0 then (if endpoint then (-3,-3) else (0,-2)) else
  if n=1 then (if endpoint then (3,1) else (2,1)) else (0,0)
def balance (w : List Nat) : ℤ :=
  if ((w.count 0)%2=0 ∧ (w.count 1)%2=0 ∧ (w.count 2)%2=0) then 8 else 0
def checkWord (endpoint : Bool) (den : ℤ) (w : List Nat)
      (p : List Nat) (f q : Array ZPair) : Bool :=
  let a := zsum (fun i => f[i]!) p
  let b := zsum (fun i => q[i]!) p
  let scale := 6*den
  let k := if endpoint then 6 else 12
  decide (timesInt k (plus a (neg b)) = timesInt scale (target endpoint w.length) ∧
      timesInt (balance w) a = (if w=[] then (scale,0) else (0,0)))
def layers : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (layers n).flatMap (fun w => ([0,1,2]:List Nat).filterMap
      (fun i => if w.getLast?=some i then none else some (w++[i])))
def wordList (n : Nat) : List (List Nat) := (List.range (n+1)).flatMap layers
def perms : List (List Nat) := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def checkPerm (w : List Nat) (long : Array (List Nat)) (p : List Nat) : Bool :=
  decide (p.map (fun i=>long[i]!) = perms.map (fun π=>w.map (fun i=>π[i]!)))
end Recovery.CoeffKernel

namespace Recovery.CoeffKernel
open Recovery.Quadratic
def signedDigit (n:Nat) : Int := if n%2=0 then (n/2:Int) else -((n/2:Int)+1)
def unpackPairs (bits : Nat) : Nat → Nat → List ZPair
  | 0,_=>[]
  | n+1,z=>
    let mask := 2^bits
    let h := z >>> bits
    let a := signedDigit (z%mask)
    let b := signedDigit (h%mask)
    (a,b)::unpackPairs bits n (h >>> bits)
end Recovery.CoeffKernel
