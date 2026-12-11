import DecoderSoundness

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery

variable {H I:Type*} [Fintype H] [DecidableEq H]

def wordValue (O:I→Mat H) (w:List I) : Mat H := (w.map O).prod

theorem word_nil (O:I→Mat H) : wordValue O []=1 := rfl

theorem word_cons (O:I→Mat H) (i:I) (w:List I) :
    wordValue O (i::w)=O i*wordValue O w := rfl

theorem word_append (O:I→Mat H) (u v:List I) :
    wordValue O (u++v)=wordValue O u*wordValue O v := by simp [wordValue]

theorem word_reverse (O:I→Mat H) (herm:∀i,(O i).IsHermitian) (u:List I) :
    wordValue O u.reverse=(wordValue O u)ᴴ := by
  induction u with
  | nil => simp [wordValue]
  | cons i u ih =>
    rw [List.reverse_cons,word_append,ih,word_cons,word_cons,word_nil,mul_one,
      Matrix.conjTranspose_mul,(herm i).eq]

def prepend [DecidableEq I] (i:I) : List I → List I
  | [] => [i]
  | j::w => if i=j then w else i::j::w

def reduceWord [DecidableEq I] (w:List I) := w.foldr prepend []

theorem prepend_value [DecidableEq I] (O:I→Mat H) (sq:∀i,O i*O i=1) (i:I) (w:List I) :
    wordValue O (prepend i w)=O i*wordValue O w := by
  cases w with
  | nil => rfl
  | cons j w =>
    by_cases hi:i=j
    · subst j;simp [prepend,word_cons,←mul_assoc,sq]
    · simp [prepend,hi,word_cons]

theorem reduce_value [DecidableEq I] (O:I→Mat H) (sq:∀i,O i*O i=1) (w:List I) :
    wordValue O (reduceWord w)=wordValue O w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change wordValue O (prepend i (reduceWord w))=_
    rw [prepend_value O sq, ih,word_cons]

theorem product_reduced [DecidableEq I] (O:I→Mat H) (herm:∀i,(O i).IsHermitian)
    (sq:∀i,O i*O i=1) (u v:List I) :
    (wordValue O u)ᴴ*wordValue O v=wordValue O (reduceWord (u.reverse++v)) := by
  rw [reduce_value O sq,word_append,word_reverse O herm]

variable {J:Type*} [Fintype J] [DecidableEq J]

def gramValue (G:Mat J) (W:J→Mat H) : Mat H :=
  ∑i,∑j,G i j • ((W i)ᴴ*W j)

theorem gramValue_pos (G:Mat J) (W:J→Mat H) (pos:G.PosSemidef) : (gramValue G W).PosSemidef := by
  classical
  let T:=pos.sqrt
  let B:=fun k => ∑i,T k i • W i
  have he : Tᴴ*T=G := by rw [pos.posSemidef_sqrt.1.eq,pos.sqrt_mul_self]
  have each (i j:J) : G i j = ∑k,star (T k i)*T k j := by rw [←he]; rfl
  have term (k:J) : (B k)ᴴ*B k = ∑i,∑j,(star (T k i)*T k j) • ((W i)ᴴ*W j) := by
    simp only [B,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Finset.sum_mul,
      Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [Finset.sum_comm];simp only [mul_comm (T k _) (star _)]
  have eq : squares B=gramValue G W := by
    unfold squares gramValue
    simp only [term,each,Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  rw [←eq]
  exact squaresPos _

#print axioms product_reduced
#print axioms gramValue_pos
end Recovery
