import FreeOperators

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
set_option linter.unusedSectionVars false
namespace Recovery
variable {I J H U K T:Type*} [Fintype H] [DecidableEq H]

theorem word_substitute (O:I→Mat H) (p:J→I) (w:List J) :
    wordValue (fun i=>O (p i)) w=wordValue O (w.map p) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons,word_cons,ih]

theorem word_signed (O:I→Mat H) (s:I→ℂ) (w:List I) :
    wordValue (fun i=>s i • O i) w = (w.map s).prod • wordValue O w := by
  induction w with
  | nil => simp [wordValue]
  | cons i w ih =>
    rw [word_cons,ih,word_cons,List.map_cons,List.prod_cons,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

def wordCombination [Fintype U] (O:I→Mat H) (b:U→ℤ) (words:U→List I) : Mat H :=
  ∑u,(b u:ℂ) • wordValue O (words u)

theorem gramExpanded [DecidableEq I] [Fintype U] [Fintype J] [DecidableEq J]
    (O:I→Mat H) (herm:∀i,(O i).IsHermitian) (sq:∀i,O i*O i=1)
    (G:J→J→ℤ) (B:J→U→ℤ) (w:U→List I) :
    gramValue (fun i j => (G i j:ℂ)) (fun i => wordCombination O (B i) w) =
    ∑i,∑j,∑u,∑v,((G i j*B i u*B j v:ℤ):ℂ) •
       wordValue O (reduceWord ((w u).reverse++w v)) := by
  unfold gramValue
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  unfold wordCombination
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  rw [product_reduced O herm sq]
  simp only [Int.cast_mul,star_intCast]
  ring_nf

theorem regroupCoefficients [Fintype T] [Fintype K] [DecidableEq K] (key:T→K) (a:T→ℤ)
    (V:K→Mat H) :
    (∑i,(a i:ℂ) • V (key i))=
    ∑k,((∑i,if key i=k then a i else 0:ℤ):ℂ) • V k := by
  classical
  simp only [Int.cast_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  have f (k:K) : ((if key i=k then a i else 0:ℤ):ℂ) • V k =
      if key i=k then (a i:ℂ) • V k else 0 := by split <;> simp [*]
  simp only [f,Finset.sum_ite_eq,Finset.mem_univ,if_true]

#print axioms gramExpanded
#print axioms regroupCoefficients
end Recovery
