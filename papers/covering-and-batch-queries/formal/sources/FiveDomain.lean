import Rectangle
namespace C03FiveFormal
open C01 C03DomainHelper C03Rectangle

/-- Flattened order x₀,…,x₄,y₀,…,y₄, low bit first. -/
def raw : (n : Nat) → Nat → Cube n
  | 0, _ => ()
  | n+1, z => (z.testBit 0,raw n (z/2))

def target (q z : Nat) : Bool :=
  (List.range 5).foldl (fun v i => v ^^ (q.testBit i && z.testBit i && z.testBit (i+5))) false

def level (w s : Nat) (e : Bool) (z : Nat) : Bool :=
  let extra := (List.range s).foldl (fun v i => v ^^ z.testBit (w+i)) false
  (target (2^w-1) z ^^ extra) == e

abbrev Dom (w s : Nat) (e : Bool) := {z : Nat // z < 1024 ∧ level w s e z = true}
def project {w s : Nat} {e : Bool} (z : Dom w s e) := raw 10 z.val
def query {w s : Nat} {e : Bool} (q : Nat) (z : Dom w s e) := target q z.val
end C03FiveFormal
