import Std
/-! Finite numerator and integer inequalities for the scalar dual witness.
The mixed entropy duality, rational-power monotonicity and its use for
complete sets are not part of this proof. -/
namespace H05Dual

abbrev BitTag := Bool × Bool × Bool
def tags : List BitTag := [(false,false,false), (false,false,true),
  (false,true,false), (false,true,true), (true,false,false), (true,false,true),
  (true,true,false), (true,true,true)]

def inner (u v : BitTag) : Bool :=
  xor (xor (u.1 && v.1) (u.2.1 && v.2.1)) (u.2.2 && v.2.2)

def numerator (x : Bool) : Nat := if x then 1 else 27

def cube (x : Bool) : Nat :=
  (tags.map (fun u => (tags.tail.map
       (fun v => numerator (xor x (inner u v)))).foldl Nat.mul 1)).sum

theorem tag_exhaustion (u : BitTag) : u ∈ tags := by
  rcases u with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem distinct : tags.Nodup := by decide

theorem at_zero : cube false = 27^7 + 7 * 27^3 := by decide
theorem at_one : cube true = 1 + 7 * 27^4 := by decide

theorem coefficient : 7^4 * 11^9 > 26^9 := by decide
theorem mass : (11*81 + 26)^3 * 81^4 > 11^3 * 82^7 := by decide

#print axioms tag_exhaustion
#print axioms distinct
#print axioms at_zero
#print axioms at_one
#print axioms coefficient
#print axioms mass
end H05Dual
