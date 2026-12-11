import AlgebraicCertificate

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery
variable {I H J U X R K:Type*} [Fintype H] [DecidableEq H]

def affinePolynomial [Fintype I] (w:I→ℝ) (s:I→X→ℝ) (a b:ℝ) (x:X) : Polynomial I :=
  goalPolynomial w s b x + Finsupp.single [] ((a-(1-b):ℝ):ℂ)

theorem affineCertificateSound [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype R] [Fintype U] [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (G:Mat J) (L:Mat K) (gpos:G.PosSemidef) (lpos:L.PosSemidef)
    (b:X→R→J→U→ℂ) (c:X→R→K→U→ℂ) (words:X→R→U→List I)
    (weight:I→ℝ) (signs:I→X→ℝ) (α β:ℝ)
    (normal:(∑x,∑r,polynomialGram G (b x r) (words x r))=Finsupp.single [] 1)
    (matchTerms:∀x,(∑r,polynomialGram G (b x r) (words x r))-
      (∑r,polynomialGram L (c x r) (words x r))=affinePolynomial weight signs α β x)
    (A:X→Mat H) (ha:physical A) :
    ∃ (O:I→Mat H) (M:POVM X H),
      (∀i,observable (O i) ∧ ∀ P,observable P → bias (signs i) A P ≤ bias (signs i) A (O i)) ∧
      (∀ N:POVM X H,score A N≤score A M) ∧
      α+β*∑i,weight i*bias (signs i) A (O i)≤score A M := by
  obtain ⟨O,hO,hop⟩:=chooseSign A ha signs
  obtain ⟨M,hm⟩:=optimalPOVM A
  have herm:=fun i => (hO i).1
  have sq:=fun i => (hO i).2.1
  let F:=fun x=>evaluate O (∑r,polynomialGram G (b x r) (words x r))
  have norm: (∑x,F x)=1:=by
    unfold F
    rw [←map_sum,normal,evaluate_single,word_nil,one_smul]
  let N:POVM X H:=
    ⟨F,fun x=>signedGramPos O herm sq G gpos _ _,norm⟩
  have dom (x:X): (F x-(gain weight signs O β x+scale (α-(1-β)) 1)).PosSemidef:= by
    have eq := congrArg (evaluate O) (matchTerms x)
    simp only [map_sub,affinePolynomial,map_add,interpretGoal,evaluate_single,word_nil] at eq
    change F x-_ = gain weight signs O β x+scale (α-(1-β)) 1 at eq
    rw [←eq,sub_sub_cancel]
    exact signedGramPos O herm sq L lpos _ _
  have lo:=Finset.sum_le_sum (s:=Finset.univ) (fun x _ => ev_le_of_dom (dom x) (ha.1 x))
  have rt x : ev (scale (α-(1-β)) (1:Mat H)) (A x)=(α-(1-β))*mass (A x) := by
    rw [scale,ev_scale];rfl
  simp only [ev_add,rt,Finset.sum_add_distrib,←Finset.mul_sum,ha.2,mul_one,payoff A ha] at lo
  refine ⟨O,M,fun i=>⟨(hO i).2.2,hop i⟩,hm,?_⟩
  have up:score A N ≤ score A M:=hm N
  change _≤score A N at lo
  linarith

#print axioms affineCertificateSound
end Recovery
