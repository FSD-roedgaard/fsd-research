import AffineCertificate
import WordRegions

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery
variable {r:ℕ} {H:Type*} [Fintype H] [DecidableEq H]

def oddSet : List (Fin r) → Finset (Fin r)
  | []=>∅
  | i::w=>let q:=oddSet w
          if i∈q then q.erase i else insert i q

def character (x:Word r) (w:List (Fin r)) : ℂ := ((w.map (fun i=>((digit (x i):ℝ):ℂ))).prod)

theorem character_parity (x:Word r) (w:List (Fin r)) :
    character x w=((parity (oddSet w) x:ℝ):ℂ) := by
  induction w with
  | nil => simp [character,oddSet,parity]
  | cons i w ih =>
    change ↑(digit (x i))*character x w=_
    rw [ih,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    simp only [oddSet]
    by_cases hi:i∈oddSet w
    · rw [if_pos hi]
      have e:=Finset.mul_prod_erase (oddSet w) (fun j=>digit (x j)) hi
      change digit (x i)*parity ((oddSet w).erase i) x=parity (oddSet w) x at e
      rw [←e,←mul_assoc]
      cases h:x i <;> simp [digit,h]
    · rw [if_neg hi]
      simp [parity,Finset.prod_insert hi]

theorem character_sum (w:List (Fin r)) :
    ∑x:Word r,character x w=if oddSet w=∅ then (Fintype.card (Word r):ℂ) else 0 := by
  simp only [character_parity,←Complex.ofReal_sum]
  by_cases h:oddSet w=∅
  · simp [h,parity]
  · rw [if_neg h,parityBalanced _ (Finset.nonempty_iff_ne_empty.mpr h)]
    simp

def twist (x:Word r) : Polynomial (Fin r)→ₗ[ℂ]Polynomial (Fin r) :=
  Finsupp.linearCombination ℂ (fun w=>Finsupp.single w (character x w))

theorem twist_at (x:Word r) (p:Polynomial (Fin r)) (w:List (Fin r)) :
    twist x p w=p w*character x w := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg,add_mul]
  | single u a =>
    rw [twist,Finsupp.linearCombination_single]
    by_cases eq:u=w
    · subst u;simp
    · simp [Finsupp.single_apply,eq]

theorem evaluateTwist (x:Word r) (O:Fin r→Mat H) (p:Polynomial (Fin r)) :
    evaluate O (twist x p) = evaluate (fun i=>((digit (x i):ℝ):ℂ) • O i) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single w a =>
    rw [twist,Finsupp.linearCombination_single,map_smul,evaluate_single,evaluate_single,word_signed]
    rfl

theorem signedNormalization (p:Polynomial (Fin r))
    (even:∀w,oddSet w=∅ → (Fintype.card (Word r):ℂ)*p w=(Finsupp.single [] 1:Polynomial (Fin r)) w) :
    ∑x:Word r,twist x p=Finsupp.single [] 1 := by
  ext w
  rw [Finsupp.finset_sum_apply]
  simp only [twist_at,←Finset.mul_sum,character_sum]
  by_cases h:oddSet w=∅
  · simpa [h,mul_comm] using even w h
  · have wn:w≠[]:=by rintro rfl; exact h rfl
    simp [h,Finsupp.single_apply,Ne.symm wn]

theorem signedUpper (f h:Polynomial (Fin r)) (α:ℝ) (v:Fin r→ℝ)
    (even:∀w,oddSet w=∅ → (Fintype.card (Word r):ℂ)*f w=(Finsupp.single [] 1:Polynomial (Fin r)) w)
    (diff:f-h=Finsupp.single [] (α:ℂ)+∑i,Finsupp.single [i] (v i:ℂ))
    (pos:∀O:Fin r→Mat H,(∀i,(O i).IsHermitian ∧ O i*O i=1) →
      (evaluate O f).PosSemidef ∧ (evaluate O h).PosSemidef)
    (A:Word r→Mat H) (ha:physical A) :
    ∃ (O:Fin r→Mat H) (M:POVM (Word r) H),
      (∀i,observable (O i) ∧ ∀ P,observable P → bias (fun x:Word r=>digit (x i)) A P≤
        bias (fun x:Word r=>digit (x i)) A (O i)) ∧ (∀N:POVM (Word r) H,score A N≤score A M) ∧
      α+(∑i,v i*bias (fun x:Word r=>digit (x i)) A (O i))≤score A M := by
  let s:=fun (i:Fin r) (x:Word r)=>digit (x i)
  obtain ⟨O,ho,hopt⟩:=chooseSign A ha s
  obtain ⟨M,hm⟩:=optimalPOVM A
  let T:=fun (x:Word r) i=>scale (s i x) (O i)
  have tinv (x:Word r) (i:Fin r):(T x i).IsHermitian ∧ T x i*T x i=1 := by
    refine ⟨hermScale _ (ho i).1,?_⟩
    simp only [T,scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,(ho i).2.1]
    cases e:x i <;> simp [s,digit,e]
  have norm : (∑x,evaluate (T x) f)=1:=by
    have e := congrArg (evaluate O) (signedNormalization f even)
    simpa only [map_sum,evaluateTwist,evaluate_single,word_nil,one_smul] using e
  let N:POVM (Word r) H:=⟨fun x=>evaluate (T x) f,fun x=>(pos (T x) (tinv x)).1,norm⟩
  have eq (x:Word r) : evaluate (T x) f-evaluate (T x) h=
      scale α 1+∑i,scale (v i*s i x) (O i) := by
    rw [←map_sub,diff,map_add,map_sum,evaluate_single]
    simp only [evaluate_single,word_cons,word_nil,mul_one,T,scale,smul_smul,Complex.ofReal_mul]
  have d (x:Word r): (N.effect x-(scale α 1+∑i,scale (v i*s i x) (O i))).PosSemidef := by
    change (evaluate (T x) f-_).PosSemidef
    rw [←eq,sub_sub_cancel];exact (pos (T x) (tinv x)).2
  have l:=Finset.sum_le_sum (s:=Finset.univ) (fun x _ => ev_le_of_dom (d x) (ha.1 x))
  have term (x:Word r) (i:Fin r) : ev (scale (v i*s i x) (O i)) (A x)=v i*(s i x*ev (O i) (A x)):=by
    rw [scale,ev_scale];ring
  have aterm (x:Word r):ev (scale α 1) (A x)=α*mass (A x):=by rw [scale,ev_scale];rfl
  simp only [ev_add,aterm,ev_sumL,term,Finset.sum_add_distrib,←Finset.mul_sum,ha.2,mul_one] at l
  rw [Finset.sum_comm] at l
  simp only [←Finset.mul_sum] at l
  have u:score A N ≤ score A M:=hm N
  exact ⟨O,M,fun i=>⟨(ho i).2.2,hopt i⟩,hm,l.trans u⟩

#print axioms character_sum
#print axioms signedNormalization
#print axioms signedUpper
end Recovery
