import BatchCoverage
import CompressedEndQData
open Recovery.Quadratic Recovery.CoeffKernel
namespace CoeffEndQ
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem columnData : (List.range 94).all (fun h=>decide (getCol h=col[h]!))=true := by decide +kernel
def rowOK (h : Nat) : Bool := (List.range g.size).all (fun i=>decide (inner rad g i (col[h]!)=(mid[h]!)[i]!)) && (List.range 94).all (fun j=>decide (outer rad (mid[h]!) (col[j]!) = (hs[h]!)[j]!))
end CoeffEndQ
