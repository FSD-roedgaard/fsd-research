import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Plurality.Four
def c3 (n : Nat) := n*(n-1)*(n-2)/6
def c4 (n : Nat) := n*(n-1)*(n-2)*(n-3)/24
def ok (k a b c : Nat) : Bool := Id.run do
  let d := k-a-b-c
  if a+b+c>k || d>c then return true
  let T := 1144*(k-1)
  return 1560*c4 k*(k-a)+T*(k-3)*(c3 a+c3 b+c3 c+c3 d)
    ≥ (1118+(if k==40 then 25 else 0))*c4 k*(k-1)
       +T*(2*(c4 a+c4 b+c4 c+c4 d)+a*b*c*d)
def cert : Bool := ((List.range 18).map (·+23)).all fun k =>
  (List.range (k+1)).all fun a => (List.range ((min a (k-a))+1)).all fun b =>
    (List.range ((min b (k-a-b))+1)).all fun c => ok k a b c
set_option maxHeartbeats 120000000
set_option maxRecDepth 2000000
theorem allProfiles : cert = true := by decide +kernel
theorem transfer (d f ρ ε : ℝ) (hρ : 5/8≤ρ) (hf : ρ-ε≤f)
    (h : (11/5)*(f-5/8)+5/8≤d) : ρ-(11/5)*ε≤d := by linarith
theorem transfer40 (d f ρ ε : ℝ) (hρ : 5/8≤ρ) (he : 0≤ε) (hf : ρ-ε≤f)
    (h : (11/5)*(f-5/8)+(40/39)*(5/8)≤d) : ρ-(11/5)*ε≤(39/40)*d := by linarith
#print axioms allProfiles
#print axioms transfer
#print axioms transfer40
end Plurality.Four
