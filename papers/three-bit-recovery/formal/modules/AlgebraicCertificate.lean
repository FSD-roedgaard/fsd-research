import PolynomialEvaluation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery
variable {I H J U X R:Type*} [Fintype H] [DecidableEq H]

abbrev Polynomial (I:Type*) := List I →₀ ℂ

def evaluate (O:I→Mat H) : Polynomial I →ₗ[ℂ] Mat H :=
  Finsupp.linearCombination ℂ (wordValue O)

theorem evaluate_single (O:I→Mat H) (w:List I) (a:ℂ) :
    evaluate O (Finsupp.single w a)=a • wordValue O w :=
  Finsupp.linearCombination_single _ _ _

def polynomialGram [Fintype J] [Fintype U] [DecidableEq I] (G:Mat J)
    (b:J→U→ℂ) (w:U→List I) : Polynomial I :=
  ∑i,∑j,∑u,∑v,Finsupp.single (reduceWord ((w u).reverse++w v))
    (G i j*star (b i u)*b j v)

theorem gramInterpretation [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq I]
    (O:I→Mat H) (herm:∀i,(O i).IsHermitian) (sq:∀i,O i*O i=1)
    (G:Mat J) (b:J→U→ℂ) (w:U→List I) :
    evaluate O (polynomialGram G b w)=gramValue G (fun i => ∑u,b i u • wordValue O (w u)) := by
  unfold polynomialGram gramValue
  simp only [map_sum,evaluate_single]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  rw [product_reduced O herm sq]
  ring_nf

theorem signedGramPos [Fintype J] [DecidableEq J] [Fintype U] [Fintype R] [DecidableEq I]
    (O:I→Mat H) (herm:∀i,(O i).IsHermitian) (sq:∀i,O i*O i=1) (G:Mat J) (pos:G.PosSemidef)
    (b:R→J→U→ℂ) (w:R→U→List I) :
    (evaluate O (∑r,polynomialGram G (b r) (w r))).PosSemidef := by
  rw [map_sum]
  apply psdSum
  intro r;rw [gramInterpretation O herm sq];exact gramValue_pos _ _ pos

def goalPolynomial [Fintype I] (w:I→ℝ) (s:I→X→ℝ) (t:ℝ) (x:X) : Polynomial I :=
  Finsupp.single [] ((1-t:ℝ):ℂ) + ∑i,Finsupp.single [i] ((t*w i*s i x:ℝ):ℂ)

theorem interpretGoal [Fintype I] (O:I→Mat H) (w:I→ℝ) (s:I→X→ℝ) (t:ℝ) (x:X) :
    evaluate O (goalPolynomial w s t x)=gain w s O t x := by
  simp only [goalPolynomial,map_add,map_sum,evaluate_single,word_cons,word_nil,mul_one,gain,scale]

 
theorem scalarCertificateSound {K:Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype R] [Fintype U] [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (G:Mat J) (L:Mat K) (gpos:G.PosSemidef) (lpos:L.PosSemidef)
    (b:X→R→J→U→ℂ) (c:X→R→K→U→ℂ) (words:X→R→U→List I)
    (weight:I→ℝ) (signs:I→X→ℝ) (t:ℝ)
    (normal:(∑x,∑r,polynomialGram G (b x r) (words x r))=Finsupp.single [] 1)
    (matchTerms:∀x,(∑r,polynomialGram G (b x r) (words x r))-
      (∑r,polynomialGram L (c x r) (words x r))=goalPolynomial weight signs t x)
    (A:X→Mat H) (physicalA:physical A) :
    ∃ (O:I→Mat H) (M:POVM X H),
      (∀i,observable (O i) ∧ ∀ P,observable P → bias (signs i) A P ≤ bias (signs i) A (O i)) ∧
      (∀ N:POVM X H,score A N≤score A M) ∧
      1-score A M ≤ t*(1-∑i,weight i*bias (signs i) A (O i)) := by
  apply optimalDecoderSound A physicalA weight signs t
  intro O hO
  have herm:=fun i => (hO i).1
  have sq:=fun i => (hO i).2
  refine ⟨fun x=>evaluate O (∑r,polynomialGram G (b x r) (words x r)),
    fun x => signedGramPos O herm sq G gpos _ _,?_,?_⟩
  · rw [←map_sum,normal,evaluate_single,word_nil,one_smul]
  · intro x
    rw [←interpretGoal,←matchTerms,map_sub,sub_sub_cancel]
    exact signedGramPos O herm sq L lpos _ _

#print axioms gramInterpretation
#print axioms scalarCertificateSound
end Recovery
