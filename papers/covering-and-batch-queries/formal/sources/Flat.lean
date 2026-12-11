import Coordinates
import FiveDomain

set_option maxHeartbeats 600000
namespace C03FiveBridge
open C01 C02Compile HammingUpper Finset C03DomainHelper
open scoped BigOperators

def sep (z : Nat) (i : I) : F × F := (enc (z.testBit i),enc (z.testBit (i.val+5)))
def numMask (q : Nat) (i : I) := q.testBit i.val

theorem read_flag (n z : Nat) (i : Fin n) :
    coord n (C03FiveFormal.raw n z) i = z.testBit i := by
  induction n generalizing z with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (by rfl) (fun j => ?_) i
    exact (ih (z/2) j).trans (Nat.testBit_div_two _ _)

theorem rawFlag (n : Nat) (i : Fin n) : Aff n (fun x => coord n x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (by exact headAff) (fun j => ?_) i
    exact ⟨false,_,ih j,by intros; simp [coord]⟩

theorem constantAffine (n : Nat) (b : Bool) : Aff n (fun _ => b) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨false,_,ih,by intros; simp⟩

theorem flat_affine {f : P → F} (hf : affine f) :
    ∃ g : Wire (Cube 10), Aff 10 g ∧ ∀ z : Nat, g (C03FiveFormal.raw 10 z) = dec (f (sep z)) := by
  classical
  obtain ⟨v,u,t,h⟩ := hf
  let l (i : I) := (⟨i.val,by omega⟩ : Fin 10)
  let r (i : I) := (⟨i.val+5,by omega⟩ : Fin 10)
  let a (i : I) (x : Cube 10) := enc (coord 10 x (l i))
  let b (i : I) (x : Cube 10) := enc (coord 10 x (r i))
  let s (x : Cube 10) := ∑ i, (u i * a i x + t i * b i x)
  have cs := affClosed 10
  have ha (i : I) : Aff 10 (wire (a i)) := by
    simpa only [a,wire_enc] using rawFlag 10 (l i)
  have hb (i : I) : Aff 10 (wire (b i)) := by
    simpa only [b,wire_enc] using rawFlag 10 (r i)
  have hsum : Aff 10 (wire s) := by
    apply free_sum cs univ
    intro i
    rw [show wire (fun x => u i * a i x + t i * b i x) = _ from addwire _ _]
    exact cs.xor (constant_select cs _ (ha i) _) (constant_select cs _ (hb i) _)
  refine ⟨wire (fun x => v+s x),?_,?_⟩
  · rw [show wire (fun x => v+s x) = _ from addwire (fun _ => v) s]
    exact cs.xor (constantAffine _ (dec v)) hsum
  · intro z
    change dec (v+s _) = _
    rw [h]; congr 2


theorem fold_bits (n : Nat) (f : Nat → Bool) :
    enc ((List.range n).foldl (fun v i => v ^^ f i) false) = ∑ i : Fin n, enc (f i) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,Fin.sum_univ_castSucc]
    simpa only [List.foldl_cons,List.foldl_nil,enc_xor,Fin.coe_castSucc,Fin.val_last] using
      congrArg (fun x => x + enc (f n)) ih

theorem target_match (q z : Nat) :
    enc (C03FiveFormal.target q z) = query (numMask q) (sep z) := by
  unfold C03FiveFormal.target query
  rw [fold_bits]
  simp [numMask,sep,enc_and]

def extra (w s z : Nat) := (List.range s).foldl (fun v i => v ^^ z.testBit (w+i)) false

theorem mask_prefix : ∀ w : Fin 6, ∀ i : I,
    enc ((2^w.val-1).testBit i) = (if i.val<w.val then 1 else 0 : F) := by decide

theorem sum_shape (w s : Fin 6) (hs : w.val+s.val ≤ 5) (X Y : Nat → F) :
    (∑ i : I, normalTerm (canonical w s i) (X i) (Y i)) =
      (∑ i : I, (if i.val<w.val then 1 else 0 : F)*X i*Y i) + ∑ i : Fin s.val, X (w.val+i) := by
  classical
  let A (i : Nat) : F := (if i<w.val then 1 else 0)*X i*Y i
  let B (i : Nat) : F := if w.val ≤ i ∧ i<w.val+s.val then X i else 0
  have localEq (i : I) : normalTerm (canonical w s i) (X i) (Y i) = A i + B i := by
    by_cases h1 : i.val<w.val
    · simp [canonical,normalTerm,A,B,h1,Nat.not_le_of_lt h1]
    · have hl : w.val ≤ i := Nat.le_of_not_gt h1
      by_cases h2 : i.val<w.val+s.val <;> simp [canonical,normalTerm,A,B,h1,hl,h2]
  simp_rw [localEq]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => B i),Fin.sum_univ_eq_sum_range (fun i => X (w.val+i))]
  have shrink : ∑ i ∈ range (w.val+s.val), B i = ∑ i ∈ range 5, B i := by
    apply Finset.sum_subset (Finset.range_mono hs)
    intro i hi ho
    have hn : ¬i<w.val+s.val := fun hh => ho (Finset.mem_range.mpr hh)
    simp [B,hn]
  rw [←shrink,Finset.sum_range_add]
  have left : ∑ i ∈ range w.val, B i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [B,Nat.not_le_of_lt (Finset.mem_range.mp hi)]
  rw [left,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  simp [B,lt]

theorem normal_match (w s : Fin 6) (hs : w.val+s.val ≤ 5) (z : Nat) :
    normal w s (sep z) = enc (C03FiveFormal.target (2^w.val-1) z ^^ extra w s z) := by
  rw [enc_xor,target_match]
  unfold extra
  rw [fold_bits]
  unfold normal query numMask sep
  dsimp only
  simp_rw [mask_prefix]
  exact sum_shape w s hs (fun i => enc (z.testBit i)) (fun i => enc (z.testBit (i+5)))

theorem level_match {w s : Nat} (hw : w+s≤5) (e : Bool) (z : C03FiveFormal.Dom w s e) :
    normal w s (sep z.val) = enc e := by
  have he := z.property.2
  have h := normal_match (⟨w,by omega⟩ : Fin 6) (⟨s,by omega⟩ : Fin 6)
    (by change w+s≤5; omega) z.val
  change ((C03FiveFormal.target (2^w-1) z.val ^^ extra w s z.val) == e) = true at he
  have e0 := beq_iff_eq.mp he
  exact h.trans (congrArg enc e0)

#print axioms flat_affine
#print axioms level_match
end C03FiveBridge
