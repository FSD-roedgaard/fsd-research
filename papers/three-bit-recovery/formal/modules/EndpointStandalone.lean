import EndpointWithWords
import PositiveEndS
import PositiveEndQ

import SumPOVMCoefficient

noncomputable section
open FiniteRecords WordDecisions MeasurementGeometry Recovery
namespace Recovery.EndpointDecision

 
theorem exactFromIndependentWords : IsLeast {c : ℝ | admissible c} (3+Real.sqrt 6) :=
  fromCompressedPositivity Recovery.WordGram.EndSPositive Recovery.WordGram.EndQPositive

theorem exactMeasuredFromIndependentWords :
    IsLeast {c : ℝ | BitPOVM.measuredUniversal c} ((3+Real.sqrt 6)/3) :=
  BitPOVM.sumSharp exactFromIndependentWords

#print axioms exactMeasuredFromIndependentWords
#print axioms exactFromIndependentWords
end Recovery.EndpointDecision
