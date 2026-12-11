import EndpointLiteralBridge
import EndpointSharp
import ConcreteInstance
import PositiveEndS
import PositiveEndQ
import LineEnd

import SumPOVMCoefficient

noncomputable section
open FiniteRecords WordDecisions MeasurementGeometry Recovery
namespace Recovery.EndpointDecision
open Recovery.CoeffKernel WordTopology Recovery.ConcreteInstance

set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem unrestrictedFairUpper {H : Type*} [Fintype H] [DecidableEq H]
    (A : Word 3 → Mat H) (ha : physical A) : bound A (3+Real.sqrt 6) := by
  apply actualUpper literalTopology rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _
    Recovery.WordGram.EndSPositive Recovery.WordGram.EndQPositive _ A ha
  · intro i
    exact of_decide_eq_true (CoeffEndS.allFreeCoeff i)
  · intro i
    exact of_decide_eq_true (CoeffEndQ.allFreeCoeff i)
  · exact LineEnd.allWords

theorem exactFairThreeBitCoefficient :
    IsLeast {c : ℝ | admissible c} (3+Real.sqrt 6) := by
  apply leastOfUniversalBound
  intro H instFinite instDec A h
  exact unrestrictedFairUpper A h

#print axioms unrestrictedFairUpper
theorem exactMeasuredThreeBitCoefficient :
    IsLeast {c : ℝ | BitPOVM.measuredUniversal c} ((3+Real.sqrt 6)/3) :=
  BitPOVM.sumSharp exactFairThreeBitCoefficient

#print axioms exactMeasuredThreeBitCoefficient
#print axioms exactFairThreeBitCoefficient
end Recovery.EndpointDecision
