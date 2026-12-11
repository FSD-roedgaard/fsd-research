import Std

/-! Finite certificate for the seven-point triple system. All masks are encoded
    using bits 0..6 for the nonzero binary vector labels 1..7. -/
namespace SteinerTriples
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def sites : List Nat := List.range 7
def weight (mask : Nat) := (sites.filter (fun i => mask.testBit i)).length
def xorSum (mask : Nat) := sites.foldl
    (fun s i => if mask.testBit i then s ^^^ (i+1) else s) 0
def triples : List Nat := (List.range 128).filter (fun mask => weight mask == 3)
def lines : List Nat := triples.filter (fun mask => xorSum mask == 0)
def safe : List Nat := triples.filter (fun mask => xorSum mask != 0)
def sameTranscript (query first second : Nat) : Bool :=
  (query &&& first) == (query &&& second)

/-- For every three-site query set and every block, a nonblock
    completion of its transcript exists exactly when the query set differs
    from that line. The lists explicitly enumerate the finite mask domain. -/
theorem line_transcript_has_safe_completion :
  triples.all (fun query => lines.all (fun exposed =>
    (safe.any (fun other => sameTranscript query exposed other)) ==
      (query != exposed))) = true := by decide

theorem class_counts : (triples.length, lines.length, safe.length) = (35,7,28) :=
  by decide

#print axioms line_transcript_has_safe_completion
#print axioms class_counts
end SteinerTriples
