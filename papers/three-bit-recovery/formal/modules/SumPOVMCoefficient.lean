import BitPOVM
import EndpointSharp

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
namespace Recovery.BitPOVM
open EndpointDecision
variable {H:Type*} [Fintype H] [DecidableEq H]

def measured (A:Word 3→Mat H) (c:ℝ):Prop :=
  ∃(err:Fin 3→ℝ) (M:POVM (Word 3) H),
    (∀i,IsLeast {e:ℝ | ∃N:POVM Bool H,e=1-success (fun w:Word 3=>w i) A N} (err i)) ∧
    (∀N:POVM (Word 3) H,score A N≤score A M) ∧ 1-score A M≤c*(∑i,err i)

omit [DecidableEq H] in
private theorem sum_identity (A:Word 3→Mat H) (O:Fin 3→Mat H) :
    (∑i,(1-bias (signBit i) A (O i))/2)=3*fair A O := by
  simp only [fair,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem measuredIff (A:Word 3→Mat H) (ha:physical A) (c:ℝ):measured A c ↔ bound A (3*c) := by
  constructor
  · rintro ⟨e,M,he,hm,hc⟩
    obtain ⟨O,ho,hopt⟩:=chooseSign A ha signBit
    refine ⟨O,M,fun i=>⟨(ho i).2.2,hopt i⟩,hm,?_⟩
    have eq (i:Fin 3):e i=(1-bias (signBit i) A (O i))/2 :=
      (he i).unique (optimalError (fun w:Word 3=>w i) A ha _ (ho i).2.2 (hopt i))
    simp only [eq,sum_identity,mul_left_comm c 3] at hc
    linarith only [hc]
  · rintro ⟨O,M,ho,hm,hc⟩
    refine ⟨fun i=>(1-bias (signBit i) A (O i))/2,M,fun i=>optimalError _ _ ha _ (ho i).1 (ho i).2,hm,?_⟩
    rw [sum_identity];linarith only [hc]

def measuredUniversal (c:ℝ):Prop := ∀(H:Type) [Fintype H] [DecidableEq H] (A:Word 3→Mat H),
  physical A→measured A c

theorem sumSharp {K:ℝ} (h:IsLeast {v:ℝ | admissible v} K):
  IsLeast {c:ℝ | measuredUniversal c} (K/3) := by
  constructor
  · intro H _ _ A ha
    apply (measuredIff _ ha _).mpr
    rw [show 3*(K/3)=K by ring]
    exact h.1 H A ha
  · intro c hc
    have a:admissible (3*c):=fun H _ _ A ha=>(measuredIff A ha c).mp (hc H A ha)
    have t:=h.2 a
    linarith

#print axioms measuredIff
#print axioms sumSharp
end Recovery.BitPOVM
