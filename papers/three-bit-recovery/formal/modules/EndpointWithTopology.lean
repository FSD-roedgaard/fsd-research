import EndpointAssembly
import ConcreteInstance

noncomputable section
open FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
namespace Recovery.EndpointDecision
set_option maxRecDepth 500000
set_option maxHeartbeats 0
open Recovery.ConcreteInstance Recovery.CoeffKernel Recovery.Quadratic

 
theorem fromNumericalExports
    (sc : ∀ i : Fin 3070, decide (basic CoeffEndS.hs WordTopology.fib[i.val]! = CoeffEndS.coef[i.val]!) = true)
    (qc : ∀ i : Fin 3070, decide (basic CoeffEndQ.hs WordTopology.fib[i.val]! = CoeffEndQ.coef[i.val]!) = true)
    (sp : Matrix.PosSemidef (n:=Fin 94) (fun i j => ((value CoeffEndS.rad (CoeffEndS.hs[i.val]!)[j.val]!):ℂ)))
    (qp : Matrix.PosSemidef (n:=Fin 94) (fun i j => ((value CoeffEndQ.rad (CoeffEndQ.hs[i.val]!)[j.val]!):ℂ)))
    (lc : ∀ i : Fin 3070, checkWord true CoeffEndS.den WordTopology.long[i.val]! WordTopology.orb[i.val]!
      CoeffEndS.coef CoeffEndQ.coef = true) :
    IsLeast {c : ℝ | admissible c} (3+Real.sqrt 6) := by
  exact assembleExact literalTopology rfl rfl (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) sc qc sp qp lc

#print axioms fromNumericalExports
end Recovery.EndpointDecision
