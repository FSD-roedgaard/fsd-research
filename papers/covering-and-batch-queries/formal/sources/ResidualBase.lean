import FiveDomain
import Std.Tactic.BVDecide

namespace C03Residual
open C01 C03FiveFormal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The coefficient tuple ends in the affine constant. -/
def ae : (n : Nat) → Cube (n+1) → Nat → Bool
 | 0, a, _ => a.1
 | n+1,a,z => (a.1 && z.testBit 0) ^^ ae n a.2 (z/2)

theorem reify : ∀ {n} {f : Wire (Cube n)}, Aff n f →
    ∃ a, ∀ z, f (raw n z) = ae n a z := by
  intro n
  induction n with
  | zero =>
    intro f _
    exact ⟨(f (),()),fun _ => rfl⟩
  | succ n ih =>
    rintro f ⟨b,g,hg,eqn⟩
    obtain ⟨a,ea⟩ := ih hg
    refine ⟨(b,a),fun z => ?_⟩
    change f (z.testBit 0,raw n (z/2)) = _
    rw [eqn,ea]
    rfl

def Model (w s : Nat) (e : Bool) (q : Nat) (a b f : Cube 11) : Prop :=
  ∀ z : Dom w s e, target q z = ((ae 10 a z && ae 10 b z) ^^ ae 10 f z)

def TwoRaw (w s : Nat) (e : Bool) (q : Nat)
    (a b c d f : Cube 11) : Prop :=
  ∀ z : Dom w s e, target q z = (((ae 10 a z && ae 10 b z) ^^ (ae 10 c z && ae 10 d z)) ^^ ae 10 f z)

/-- Simultaneously evaluate an affine form on a fixed list of raw words. -/
def pack {N : Nat} : (n : Nat) → Cube (n+1) → (Nat → BitVec N) → BitVec N
 | 0,a,_ => if a.1 then BitVec.allOnes N else 0
 | n+1,a,col => (if a.1 then col 0 else 0) ^^^ pack n a.2 (fun i => col (i+1))

theorem pack_bit {N} : ∀ n (a : Cube (n+1)) (col : Nat → BitVec N)
    (i : Fin N) (z : Nat),
    (∀ j, j < n → (col j).getLsbD i.val = z.testBit j) →
    (pack n a col).getLsbD i.val = ae n a z := by
  intro n
  induction n with
  | zero =>
    intro a col i z _
    cases eq : a.1 <;> simp [pack,ae,eq,i.isLt]
  | succ n ih =>
    intro a col i z hb
    have rest := ih a.2 (fun j => col (j+1)) i (z/2) (by
      intro j hj
      simpa [Nat.testBit_div_two] using hb (j+1) (by omega))
    have head := hb 0 (by omega)
    cases eq : a.1 <;> simp only [pack,ae,eq,if_true,if_false,BitVec.getLsbD_xor,BitVec.getLsbD_zero,rest,head,Bool.true_and,Bool.false_and,Bool.false_xor] <;> simp

structure Sample {w s : Nat} {e : Bool} (N : Nat) where
  point : Fin N → Dom w s e
  col : Nat → BitVec N
  consistent : ∀ i j, j < 10 → (col j).getLsbD i.val = (point i).val.testBit j

theorem sample_eq {N w s} {e} (S : @Sample w s e N) (q : Nat)
    (T : BitVec N) (t : ∀ i, T.getLsbD i.val = target q (S.point i))
    (a b c d f : Cube 11) (cut : TwoRaw w s e q a b c d f) :
    ((pack 10 a S.col &&& pack 10 b S.col) ^^^ (pack 10 c S.col &&& pack 10 d S.col)) ^^^ pack 10 f S.col = T := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ev (v : Cube 11) := pack_bit 10 v S.col ⟨i,hi⟩ (S.point ⟨i,hi⟩) (S.consistent ⟨i,hi⟩)
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_and,t ⟨i,hi⟩]
  exact (show _ from (by
    simpa only [ev] using (cut (S.point ⟨i,hi⟩)).symm : _))

end C03Residual
