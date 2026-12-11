import RowChecks
import Dominance
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix Recovery.Quadratic Recovery.FiniteData
open scoped ComplexOrder
noncomputable section
set_option linter.unnecessarySeqFocus false
namespace Recovery.Data

def nth0 : List ℤ → ℕ → ℤ
  | [],_=>0
  | a::_,0=>a
  | _::u,k+1=>nth0 u k

theorem dotFinite (n:ℕ) (u v:List ℤ) (hu:u.length≤n) :
    dot u v=∑k:Fin n,nth0 u k.val*nth0 v k.val := by
  induction n generalizing u v with
  | zero => have e: u=[]:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
            subst u;simp [dot]
  | succ n ih =>
    cases u with
    | nil => simp [dot,nth0]
    | cons a u =>
      cases v with
      | nil => simp [dot,nth0]
      | cons b v =>
        rw [Fin.sum_univ_succ]
        simp only [dot,Fin.val_zero,nth0,Fin.val_succ]
        rw [ih u v (by simpa using hu)]

theorem dotSym (u v:List ℤ) : dot u v=dot v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih => cases v with
    | nil => rfl
    | cons b v => simp [dot,ih u,mul_comm,ih v]

def raw (d:ℕ) (g:Array (Array ZPair)) (i j:ℕ) : ℝ :=
  value d ((g[min i j]!)[max i j-min i j]!)

def res (d D m:ℕ) (g:Array (Array ZPair)) (l:Array (List ℤ)) :
    Matrix (Fin g.size) (Fin g.size) ℝ := fun i j=>value d (rentry d D m g l i.val j.val)

theorem residual_entry (d D m:ℕ) (g:Array (Array ZPair)) (l:Array (List ℤ)) (i j:Fin g.size) :
    res d D m g l i j=(m:ℝ)^2*raw d g i.val j.val-(D:ℝ)*(dot l[i.val]! l[j.val]!:ℝ) := by
  simp only [res,raw,rentry,value,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  ring

theorem fold_margin (d:ℕ) (L:List ℕ) (i:ℕ) (U:ℕ→ZPair) (v:ZPair) :
    value d (L.foldl (fun z j=>if j==i then z else plus z (neg (mag d (U j)))) v) =
    value d v - (L.map (fun j=>if j=i then 0 else |value d (U j)|)).sum := by
  induction L generalizing v with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]
    by_cases h:j=i <;> simp [h,value_plus,value_neg,value_mag] <;> ring

theorem range_sum (n:ℕ) (f:ℕ→ℝ) :
    ((List.range n).map f).sum=∑j:Fin n,f j.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Fin.sum_univ_castSucc];simp

theorem residual_positive (d D m:ℕ) (g:Array (Array ZPair)) (l:Array (List ℤ))
   (rows:∀i:Fin g.size,checked d D m g l i.val=true) : (res d D m g l).PosSemidef := by
  apply dominantPSD
  · ext i j
    change res d D m g l j i=res d D m g l i j
    rw [residual_entry,residual_entry,dotSym l[j.val]!]
    simp only [raw,min_comm j.val i.val,max_comm j.val i.val]
  · intro i
    have h:0≤value d (margin d D m g l i.val) := (nonnegative_iff _ _).mp (rows i)
    unfold margin at h
    rw [fold_margin,range_sum] at h
    have eq : ∑j:Fin g.size,(if j.val=i.val then (0:ℝ) else |value d (rentry d D m g l i.val j.val)|) =
        ∑j ∈ Finset.univ.erase i, |res d D m g l i j| := by
      calc
        _=∑j:Fin g.size,if j=i then 0 else |res d D m g l i j| := by
          apply Finset.sum_congr rfl;intro j _
          by_cases e:j=i
          · simp [e]
          · have e':j.val≠i.val:=fun k=>e (Fin.ext k)
            simp [e,e',res]
        _=_:= by rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)];simp [Finset.sum_congr rfl (fun j h=>if_neg (Finset.mem_erase.mp h).1)]
    rw [eq] at h
    exact sub_nonneg.mp h

theorem realScale {N:Type*} [Fintype N] [DecidableEq N] {A:Matrix N N ℝ}
    (h:A.PosSemidef) {t:ℝ} (ht:0≤t) : (t • A).PosSemidef := by
  have u:=h.mul_mul_conjTranspose_same (Real.sqrt t • (1:Matrix N N ℝ))
  simpa only [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,smul_smul,Real.mul_self_sqrt ht] using u

theorem complexLift {N:Type*} [Fintype N] [DecidableEq N] (A:Matrix N N ℝ) (h:A.PosSemidef) :
    Matrix.PosSemidef (n:=N) (fun i j=> ((A i j:ℝ):ℂ)) := by
  let φ:Matrix N N ℝ→+*Matrix N N ℂ:=Complex.ofRealHom.mapMatrix
  let V:=h.sqrt
  have tr: (φ V)ᴴ=φ V := by
    ext i j
    change star ((V j i:ℝ):ℂ)=((V i j:ℝ):ℂ)
    have hp:=congrArg (fun T:Matrix N N ℝ=>T i j) h.posSemidef_sqrt.1.eq
    change star (V j i)=V i j at hp
    simpa using congrArg (fun z:ℝ=>(z:ℂ)) hp
  have eq: (φ V)ᴴ*φ V=φ A:=by rw [tr,←map_mul,h.sqrt_mul_self]
  change (φ A).PosSemidef
  rw [←eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem checkedGramPSD (d D m width:ℕ) (g:Array (Array ZPair)) (l:Array (List ℤ))
    (hm:0<m) (shape:∀i:Fin g.size,l[i.val]!.length≤width)
    (rows:∀i:Fin g.size,checked d D m g l i.val=true) :
    Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw d g i.val j.val:ℂ)) := by
  let T:Matrix (Fin g.size) (Fin width) ℝ:=fun i k=>(nth0 l[i.val]! k.val:ℝ)
  have dotEq (i j:Fin g.size):(T*Tᴴ) i j=(dot l[i.val]! l[j.val]!:ℝ) := by
    rw [dotFinite width _ _ (shape i)]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,T]
  have h:= (residual_positive d D m g l rows).add
    (realScale (Matrix.posSemidef_self_mul_conjTranspose T) (show 0≤(D:ℝ) by positivity))
  have mp:(0:ℝ)<(m:ℝ)^2:=by positivity
  apply complexLift
  convert realScale h (inv_nonneg.mpr mp.le) using 1
  ext i j
  change raw d g i.val j.val=((m:ℝ)^2)⁻¹ * (res d D m g l i j+(D:ℝ)*(T*Tᴴ) i j)
  rw [residual_entry,dotEq,sub_add_cancel,←mul_assoc,inv_mul_cancel₀ mp.ne',one_mul]

#print axioms checkedGramPSD
end Recovery.Data
