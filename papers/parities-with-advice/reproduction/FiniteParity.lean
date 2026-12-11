import Std

namespace FiniteParity

/-- Count set bits in the low five positions; n is the number of positions. -/
def wt : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => a % 2 + wt n (a / 2)

def parity (x q : Nat) : Nat := wt 5 (Nat.land x q) % 2
def useCache (q : Nat) : Bool := decide (wt 5 q > 2)
def residual (q : Nat) : Nat := if useCache q then Nat.xor 31 q else q

theorem residualWeight : ∀ q : Fin 32, wt 5 (residual q.val) ≤ 2 := by decide
theorem decodeAll : ∀ x q : Fin 32,
    (parity x.val (residual q.val) + (if useCache q.val then parity x.val 31 else 0)) % 2 =
      parity x.val q.val := by decide
theorem ballSize : ((List.range 32).filter fun q => wt 5 q ≤ 2).length = 16 := by decide
theorem exactClassicalVolume : ((List.range 32).filter fun q => wt 5 q ≤ 1).length = 6 := by decide

#print axioms residualWeight
#print axioms decodeAll
#print axioms ballSize
#print axioms exactClassicalVolume
end FiniteParity
