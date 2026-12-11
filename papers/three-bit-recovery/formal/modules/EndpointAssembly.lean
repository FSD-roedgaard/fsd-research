import EndpointLiteralBridge
import EndpointSharp

noncomputable section
open FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
namespace Recovery.EndpointDecision
open Recovery.FiberBridge Recovery.CoeffKernel Recovery.Quadratic

 
theorem assembleExact (top : IndexedTopology)
    (hn : top.n=94) (hk : top.keys=List.range 3070)
    (hw : ∀ i, top.words i = WordTopology.long[i]!)
    (hf : ∀ i, top.fib i = WordTopology.fib[i]!)
    (ho : ∀ i, top.orb i = WordTopology.orb[i]!)
    (sc : ∀ i : Fin 3070, decide (basic CoeffEndS.hs WordTopology.fib[i.val]! = CoeffEndS.coef[i.val]!) = true)
    (qc : ∀ i : Fin 3070, decide (basic CoeffEndQ.hs WordTopology.fib[i.val]! = CoeffEndQ.coef[i.val]!) = true)
    (sp : Matrix.PosSemidef (n:=Fin 94) (fun i j => ((value CoeffEndS.rad (CoeffEndS.hs[i.val]!)[j.val]!):ℂ)))
    (qp : Matrix.PosSemidef (n:=Fin 94) (fun i j => ((value CoeffEndQ.rad (CoeffEndQ.hs[i.val]!)[j.val]!):ℂ)))
    (lc : ∀ i : Fin 3070, checkWord true CoeffEndS.den WordTopology.long[i.val]! WordTopology.orb[i.val]!
      CoeffEndS.coef CoeffEndQ.coef = true) :
    IsLeast {c : ℝ | admissible c} (3+Real.sqrt 6) := by
  apply leastOfUniversalBound
  intro H instFinite instDec A h
  exact actualUpper top hn hk hw hf ho (fun i => of_decide_eq_true (sc i)) (fun i => of_decide_eq_true (qc i))
    sp qp lc A h

#print axioms assembleExact
end Recovery.EndpointDecision
