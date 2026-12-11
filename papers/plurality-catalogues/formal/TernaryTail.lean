import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Plurality.Ternary

def c3 (n : Nat) : Nat := n*(n-1)*(n-2)/6
def c4 (n : Nat) : Nat := n*(n-1)*(n-2)*(n-3)/24

def profileOK (k a b : Nat) : Bool := Id.run do
  let c := k-a-b
  if a+b>k || b>a || c>b then return true
  let t := (k-3)*(c3 a+c3 b+c3 c)-2*(c4 a+c4 b+c4 c)
  let bonus := if k==28 then 88 else 0
  return 4374*(c4 k)*(k-a) + 3645*(k-1)*t ≥ (3726+bonus)*(k-1)*(c4 k)

def tailCert : Bool :=
  ((List.range 12).map (·+17)).all fun k =>
    (List.range (k+1)).all fun a => (List.range (k+1)).all (profileOK k a)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem allProfiles : tailCert = true := by decide +kernel

theorem localQuantitative (f d ρ ε : ℝ) (ref : 44/81 ≤ ρ)
    (measured : ρ - ε ≤ f) (cert : (5/2)*(f-44/81)+44/81 ≤ d) :
    ρ-(5/2)*ε ≤ d := by linarith

theorem largeQuantitative (f d ρ ε : ℝ) (ref : 44/81 ≤ ρ) (e : 0 ≤ ε)
    (measured : ρ - ε ≤ f) (cert : (5/2)*(f-44/81)+(28/27)*(44/81) ≤ d) :
    ρ-(5/2)*ε ≤ (27/28)*d := by linarith

#print axioms allProfiles
#print axioms localQuantitative
#print axioms largeQuantitative
end Plurality.Ternary
