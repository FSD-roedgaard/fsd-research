import CompressedEndQData
import FastJoin
import FastTopology
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndQ
open CoeffEndQ
set_option maxRecDepth 500000
set_option maxHeartbeats 0
def coeffOK (i:Nat) := decide (basic hs WordTopology.fib[i]! = coef[i]!)
def groupAt (k:Nat) := checkGroup hs WordTopology.fibChunks[k]! coefChunks[k]!
theorem cw : chunkWidth 48 coefChunks.toList=true:=by decide +kernel
theorem fw : chunkWidth 48 WordTopology.fibChunks.toList=true:=Recovery.FastTopology.fibWidth
#print axioms cw
end FreeEndQ
