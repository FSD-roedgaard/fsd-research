import Embedding
import Mathlib.Data.Matrix.Block
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder
namespace FiniteRecords.Flag
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def block (A : Mat n) (B : Mat m) : Mat (n⊕m) := fromBlocks A 0 0 B
def left (M : Mat (n⊕m)) : Mat n := M.toBlocks₁₁
def right (M : Mat (n⊕m)) : Mat m := M.toBlocks₂₂
theorem takeL (A : Mat n) (B : Mat m) : left (block A B)=A := rfl
theorem takeR (A : Mat n) (B : Mat m) : right (block A B)=B := rfl
theorem blk1 : block (1:Mat n) (1:Mat m)=1 := fromBlocks_one
theorem blkAdd (A C : Mat n) (B D : Mat m) : block (A+C) (B+D)=block A B+block C D := by
  ext (i|i) (j|j) <;> simp [block,fromBlocks]
theorem blkSub (A C : Mat n) (B D : Mat m) : block (A-C) (B-D)=block A B-block C D := by
  ext (i|i) (j|j) <;> simp [block,fromBlocks]
theorem leftOne : left (1:Mat (n⊕m))=1 := by rw [← blk1];rfl
theorem rightOne : right (1:Mat (n⊕m))=1 := by rw [← blk1];rfl

theorem bp {A : Mat n} {B : Mat m} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (block A B).PosSemidef := by
  let S := block ha.sqrt hb.sqrt
  have eq : Sᴴ*S=block A B := by
    simp [S,block,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
      ha.posSemidef_sqrt.1.eq,hb.posSemidef_sqrt.1.eq,ha.sqrt_mul_self,hb.sqrt_mul_self]
  exact eq ▸ Matrix.posSemidef_conjTranspose_mul_self S

theorem lp {M : Mat (n⊕m)} (h : M.PosSemidef) : (left M).PosSemidef :=
  h.submatrix Sum.inl
theorem rp {M : Mat (n⊕m)} (h : M.PosSemidef) : (right M).PosSemidef :=
  h.submatrix Sum.inr
theorem sc {M : Mat n} (h : M.PosSemidef) {t : ℝ} (ht : 0≤t) :
    ((t:ℂ) • M).PosSemidef := by
  rw [← spectralRep h.1,← rep_scale]
  exact (rep_pos_iff _ _).mpr (fun i => mul_nonneg ht (h.eigenvalues_nonneg i))

def mix (t : ℝ) (A : Mat n) (B : Mat m) := block ((t:ℂ) • A) (((1-t:ℝ):ℂ) • B)
private theorem evRightScale {k : Type*} [Fintype k] [DecidableEq k] (c : ℝ) (L Q : Mat k) : ev L ((c:ℂ) • Q)=c*ev L Q := by
  rw [ev_comm L _,ev_scale,ev_comm Q L]

theorem evMix (t : ℝ) (M : Mat (n⊕m)) (A : Mat n) (B : Mat m) :
    ev M (mix t A B)=t*ev (left M) A+(1-t)*ev (right M) B := by
  rw [← evRightScale t (left M) A,← evRightScale (1-t) (right M) B]
  have gen (A : Mat n) (B : Mat m) : ev M (block A B)=ev (left M) A+ev (right M) B := by
    change (trace (M*fromBlocks A 0 0 B)).re=_
    conv_lhs => rw [← fromBlocks_toBlocks M,fromBlocks_multiply]
    simp [ev,Matrix.trace,Fintype.sum_sum_type,fromBlocks,left,right]
  exact gen _ _

def qLeft (Q : FourPOVM (n⊕m)) : FourPOVM n where
  pp := left Q.pp
  mm := left Q.mm
  pm := left Q.pm
  mp := left Q.mp
  p1 := lp Q.p1
  p2 := lp Q.p2
  p3 := lp Q.p3
  p4 := lp Q.p4
  total := (congrArg left Q.total).trans leftOne

def qRight (Q : FourPOVM (n⊕m)) : FourPOVM m where
  pp := right Q.pp
  mm := right Q.mm
  pm := right Q.pm
  mp := right Q.mp
  p1 := rp Q.p1
  p2 := rp Q.p2
  p3 := rp Q.p3
  p4 := rp Q.p4
  total := (congrArg right Q.total).trans rightOne

def qBoth (Q : FourPOVM n) (D : FourPOVM m) : FourPOVM (n⊕m) where
  pp := block Q.pp D.pp
  mm := block Q.mm D.mm
  pm := block Q.pm D.pm
  mp := block Q.mp D.mp
  p1 := bp Q.p1 D.p1
  p2 := bp Q.p2 D.p2
  p3 := bp Q.p3 D.p3
  p4 := bp Q.p4 D.p4
  total := by rw [←blkAdd,←blkAdd,←blkAdd,Q.total,D.total,blk1]

def Obs {k : Type*} [Fintype k] [DecidableEq k] (O : Mat k) :=
  ((1:Mat k)-O).PosSemidef ∧ ((1:Mat k)+O).PosSemidef
theorem obsLeft {O : Mat (n⊕m)} (h : Obs O) : Obs (left O) := by
  obtain ⟨h1,h2⟩ := h
  unfold Obs
  rw [← leftOne (n:=n) (m:=m)]
  exact ⟨lp h1,lp h2⟩
theorem obsRight {O : Mat (n⊕m)} (h : Obs O) : Obs (right O) := by
  obtain ⟨h1,h2⟩ := h
  unfold Obs
  rw [← rightOne (n:=n) (m:=m)]
  exact ⟨rp h1,rp h2⟩
theorem obsBoth {O : Mat n} {T : Mat m} (h : Obs O) (k : Obs T) : Obs (block O T) := by
  unfold Obs
  rw [← blk1,←blkSub,←blkAdd]
  exact ⟨bp h.1 k.1,bp h.2 k.2⟩

#print axioms evMix
#print axioms qBoth
end FiniteRecords.Flag
