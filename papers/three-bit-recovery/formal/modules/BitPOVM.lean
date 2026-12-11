import EndpointDecision

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
namespace Recovery.BitPOVM
variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

def success (a:X→Bool) (A:X→Mat H) (N:POVM Bool H):ℝ:=∑x,ev (N.effect (a x)) (A x)
def contrast (N:POVM Bool H):Mat H := N.effect false - N.effect true

theorem norm (N:POVM Bool H):N.effect false+N.effect true=1 := by
  simpa [Fintype.sum_bool,add_comm] using N.complete

theorem contrastObservable (N:POVM Bool H):observable (contrast N) := by
  have e:=norm N
  constructor
  · have eq:(1:Mat H)-contrast N=N.effect true+N.effect true:=by rw [←e]; unfold contrast;abel
    exact eq ▸ (N.psd true).add (N.psd true)
  · have eq:(1:Mat H)+contrast N=N.effect false+N.effect false:=by rw [←e]; unfold contrast;abel
    exact eq ▸ (N.psd false).add (N.psd false)

def test (O:Mat H) (ho:observable O):POVM Bool H where
  effect b:=if b then scale (1/2) (1-O) else scale (1/2) (1+O)
  psd b:=by cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
              first | exact scale_pos ho.1 (by norm_num) | exact scale_pos ho.2 (by norm_num)
  complete:=by
    simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,scale,←smul_add]
    have eq:(1:Mat H)-O+(1+O)=1+1:=by abel
    rw [eq,smul_add,←add_smul]
    norm_num

theorem testContrast (O:Mat H) (ho:observable O):contrast (test O ho)=O := by
  simp only [contrast,test,Bool.false_eq_true,if_false,if_true,scale,←smul_sub]
  have eq:(1:Mat H)+O-(1-O)=O+O:=by abel
  rw [eq,smul_add,←add_smul]
  norm_num

theorem biasSuccess (a:X→Bool) (A:X→Mat H) (ha:physical A) (N:POVM Bool H):
    bias (fun x=>digit (a x)) A (contrast N)=2*success a A N-1 := by
  have n :=norm N
  have h (x:X):ev (N.effect false) (A x)+ev (N.effect true) (A x)=mass (A x):= by
    rw [←ev_add,n];rfl
  have term (x:X):digit (a x)*ev (contrast N) (A x)=2*ev (N.effect (a x)) (A x)-mass (A x):= by
    cases b:a x <;> simp only [digit,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,contrast,ev_sub] <;> linarith [h x]
  simp only [bias,term,Finset.sum_sub_distrib,←Finset.mul_sum,ha.2,success]

theorem optimalError (a:X→Bool) (A:X→Mat H) (ha:physical A) (O:Mat H)
    (ho:observable O) (optimal:∀B,observable B→bias (fun x=>digit (a x)) A B≤bias (fun x=>digit (a x)) A O):
    IsLeast {e:ℝ | ∃N:POVM Bool H,e=1-success a A N}
    ((1-bias (fun x=>digit (a x)) A O)/2) := by
  have self:=biasSuccess a A ha (test O ho)
  rw [testContrast] at self
  constructor
  · exact ⟨test O ho,by linarith⟩
  · rintro e ⟨N,rfl⟩
    have h:=optimal (contrast N) (contrastObservable N)
    rw [biasSuccess a A ha N] at h
    linarith

open EndpointDecision

 
theorem fromFair {A:Word 3→Mat H} (ha:physical A) (h:bound A (3+Real.sqrt 6)) :
    ∃(err:Fin 3→ℝ) (M:POVM (Word 3) H),
      (∀i,IsLeast {e:ℝ | ∃N:POVM Bool H,e=1-success (fun w:Word 3=>w i) A N} (err i)) ∧
      (∀N:POVM (Word 3) H,score A N≤score A M) ∧
      1-score A M≤(1+Real.sqrt 6/3)*(∑i,err i) := by
  obtain ⟨O,M,ho,hm,hc⟩:=h
  let err:=fun i:Fin 3=>(1-bias (signBit i) A (O i))/2
  refine ⟨err,M,fun i=>optimalError _ _ ha _ (ho i).1 (ho i).2,hm,?_⟩
  have a:(∑i,err i)=3*fair A O:=by
    simp only [err,fair,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [a]
  linarith only [hc]

#print axioms biasSuccess
#print axioms optimalError
#print axioms fromFair
end Recovery.BitPOVM
