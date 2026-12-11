import ChunkLookup
import CoefficientChecks
namespace Recovery.FastJoin
open Recovery.Quadratic Recovery.CoeffKernel Recovery.TopologyAdapter
def zipped (f:A→B→Bool) : List A→List B→Bool
  | [],[]=>true
  | x::xs,y::ys=>f x y && zipped f xs ys
  | _,_=>false
theorem zipped_at [Inhabited A] [Inhabited B] (f:A→B→Bool) (xs:List A) (ys:List B)
    (h:zipped f xs ys=true) (empty:f default default=true) (i:ℕ) : f xs[i]! ys[i]! = true := by
  induction xs generalizing ys i with
  | nil =>
    cases ys with
    | nil => simpa using empty
    | cons => simp [zipped] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipped] at h
    | cons y ys =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | zero => simpa using a
      | succ i => simpa using ih ys b i
def chunkGet [Inhabited A] (t:Array (Array A)) (i:ℕ) : A := (t[i/48]!)[i%48]!
def flat [Inhabited A] (t:Array (Array A)) := t.foldl (·++·) #[]
theorem to_chunk [Inhabited A] (t:Array (Array A)) (h:chunkWidth 48 t.toList=true) (i:ℕ) :
    (flat t)[i]! = chunkGet t i :=
  chunkLookup 48 (by decide) t h i
def checkGroup (h:Rows) (f:Array (List (Nat×Nat))) (co:Array ZPair) :=
  zipped (fun a b=>decide (basic h a=b)) f.toList co.toList
theorem group_sound (h:Rows) (f:Array (Array (List (Nat×Nat)))) (co:Array (Array ZPair))
    (fw:chunkWidth 48 f.toList=true) (cw:chunkWidth 48 co.toList=true)
    (audit:∀ k:Fin 64,checkGroup h f[k.val]! co[k.val]! = true) (i:Fin 3070) :
    decide (basic h (flat f)[i.val]! = (flat co)[i.val]!) = true := by
  rw [to_chunk _ fw,to_chunk _ cw]
  have hB : i.val/48 <64 := by omega
  have H := zipped_at (fun a b=>decide (basic h a=b)) _ _ (audit ⟨_,hB⟩) (by rfl) (i.val%48)
  simpa only [chunkGet,arrayListGet] using H

def word (en:Bool) (den:ℤ) (w : List Nat) (p:List Nat)
    (a q:ℕ→ZPair) : Bool :=
  let s:=zsum a p
  let t:=zsum q p
  let den':=6*den
  let k:=if en then 6 else 12
  decide (timesInt k (plus s (neg t)) = timesInt den' (target en w.length) ∧
    timesInt (balance w) s=(if w=[] then (den',0) else (0,0)))
theorem word_sound (en:Bool) (den:ℤ) (w p:List Nat)
    (s q:Array (Array ZPair)) (sw:chunkWidth 48 s.toList=true) (qw:chunkWidth 48 q.toList=true) :
    checkWord en den w p (flat s) (flat q) = word en den w p (chunkGet s) (chunkGet q) := by
  simp only [checkWord,word,to_chunk _ sw,to_chunk _ qw]
#print axioms group_sound
#print axioms word_sound
end Recovery.FastJoin
