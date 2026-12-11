import EndpointWithTopology
import FreeEndS
import FreeEndQ
import LineEndFree

noncomputable section
open FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
namespace Recovery.EndpointDecision
open Recovery.CoeffKernel Recovery.Quadratic
set_option maxRecDepth 500000
set_option maxHeartbeats 0

 
theorem fromCompressedPositivity
    (sp : Matrix.PosSemidef (n:=Fin 94) (fun i j => ((value CoeffEndS.rad (CoeffEndS.hs[i.val]!)[j.val]!):ℂ)))
    (qp : Matrix.PosSemidef (n:=Fin 94) (fun i j => ((value CoeffEndQ.rad (CoeffEndQ.hs[i.val]!)[j.val]!):ℂ))) :
    IsLeast {c : ℝ | admissible c} (3+Real.sqrt 6) :=
  fromNumericalExports FreeEndS.allFreeCoeff FreeEndQ.allFreeCoeff sp qp LineEndFree.allWords

#print axioms fromCompressedPositivity
end Recovery.EndpointDecision
