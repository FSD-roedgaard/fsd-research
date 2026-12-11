import PhysicalLine
import FairThreeAttainment

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
namespace Recovery.EndpointDecision
open Recovery.FiberBridge Recovery.CoeffKernel Recovery.Quadratic

abbrev signBit (i : Fin 3) (x : Word 3) : ℝ := digit (x i)

def fair (A : Word 3 → Mat H) [Fintype H] (O : Fin 3 → Mat H) : ℝ :=
  (1 - (∑ i, bias (signBit i) A (O i)) / 3) / 2

def bound {H : Type*} [Fintype H] [DecidableEq H] (A : Word 3 → Mat H) (c : ℝ) : Prop :=
  ∃ (O : Fin 3 → Mat H) (M : POVM (Word 3) H),
    (∀ i, observable (O i) ∧ ∀ B, observable B → bias (signBit i) A B ≤ bias (signBit i) A (O i)) ∧
    (∀ N : POVM (Word 3) H, score A N ≤ score A M) ∧ 1 - score A M ≤ c * fair A O

theorem upperOfCertificate {H : Type*} [Fintype H] [DecidableEq H]
    (top : IndexedTopology) (den : ℤ) (hd : 0 < den) (g q : NumericGram top 6)
    (checks : ∀ k ∈ top.keys, checkWord true den (top.words k) (top.orb k) g.coef q.coef = true)
    (A : Word 3 → Mat H) (ha : physical A) : bound A (3 + Real.sqrt 6) := by
  obtain ⟨O,M,ho,hm,h⟩ := indexedCertificate top 6 true den hd g q checks A ha
  refine ⟨O,M,ho,hm,?_⟩
  have h0 : scaledTarget 6 true 0 = -(1+Real.sqrt 6)/2 := by
    norm_num [scaledTarget,target,value]; ring
  have h1 : scaledTarget 6 true 1 = (3+Real.sqrt 6)/6 := by
    norm_num [scaledTarget,target,value]
  rw [h0,h1,← Finset.mul_sum] at h
  unfold fair
  linarith only [h]

def asWord (x : Fin 8) : Word 3 := fun i => x.val.testBit i.val

def labelEquiv : Fin 8 ≃ Word 3 := Equiv.ofBijective asWord ⟨by decide, by decide⟩

def pull {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H]
    (e : X ≃ Y) (M : POVM Y H) : POVM X H where
  effect x := M.effect (e x)
  psd x := M.psd (e x)
  complete := (e.sum_comp M.effect).trans M.complete

def witness : Word 3 → Mat FairThree.H := fun x => FairThree.A (labelEquiv.symm x)

theorem witnessPhysical : physical witness := by
  constructor
  · intro x; exact FairThree.physicalFour.1 _
  · exact (labelEquiv.symm.sum_comp (fun x => mass (FairThree.A x))).trans FairThree.physicalFour.2

theorem witnessBias (i : Fin 3) (O : Mat FairThree.H) :
    bias (signBit i) witness O = bias (FairThree.sig i) FairThree.A O := by
  have hs (x : Fin 8) : signBit i (labelEquiv x) = FairThree.sig i x := by
    unfold FairThree.sig FairThree.chi
    change digit (x.val.testBit i.val) = _
    cases h : x.val.testBit i.val <;> simp [digit,h]
  rw [bias,bias,←labelEquiv.sum_comp (fun y => signBit i y * ev O (witness y))]
  simp [witness,hs]

theorem witnessScore (M : POVM (Word 3) FairThree.H) :
    score witness M = score FairThree.A (pull labelEquiv M) := by
  rw [score,score,←labelEquiv.sum_comp (fun y => ev (M.effect y) (witness y))]
  simp [witness,pull]

 
theorem lowerOfWitness (c : ℝ) (h : bound witness c) : 3 + Real.sqrt 6 ≤ c := by
  obtain ⟨O,M,ho,_,hc⟩ := h
  have he (i : Fin 3) :
      bias (signBit i) witness (O i) = bias (FairThree.sig i) FairThree.A (FairThree.readBit i) := by
    apply le_antisymm
    · rw [witnessBias,(FairThree.bitOptimal i).2.1]; exact (FairThree.bitOptimal i).2.2 (O i) (ho i).1
    · rw [←witnessBias]; exact (ho i).2 _ (FairThree.bitOptimal i).1
  have hq : fair witness O = (1-(∑i,bias (FairThree.sig i) FairThree.A (FairThree.readBit i))/3)/2 := by
    simp only [fair,he]
  have hw : score witness M ≤ score FairThree.A FairThree.decoding := by
    rw [witnessScore,FairThree.wholeExact.1]
    exact FairThree.wholeExact.2 _
  obtain ⟨hp,hpos⟩ := FairThree.sharpRatio
  rw [hq] at hc
  apply le_of_mul_le_mul_right (a := (1-(∑i,bias (FairThree.sig i) FairThree.A (FairThree.readBit i))/3)/2) _ hpos
  linarith only [hw,hp,hc]

#print axioms upperOfCertificate
#print axioms lowerOfWitness
end Recovery.EndpointDecision
