import EndpointDecision

noncomputable section
open FiniteRecords WordDecisions MeasurementGeometry Recovery
namespace Recovery.EndpointDecision

 
def admissible (c : ℝ) : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H] (A : Word 3 → Mat H), physical A → bound A c

theorem leastOfUniversalBound (h : admissible (3+Real.sqrt 6)) :
    IsLeast {c : ℝ | admissible c} (3+Real.sqrt 6) := by
  refine ⟨h,?_⟩
  intro c hc
  apply lowerOfWitness
  exact hc FairThree.H witness witnessPhysical

#print axioms leastOfUniversalBound
end Recovery.EndpointDecision
