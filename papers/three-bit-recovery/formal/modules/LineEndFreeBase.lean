import FreeEndSBase
import FreeEndQBase
import FastJoin
open Recovery.FastJoin Recovery.TopologyAdapter
open Recovery.Quadratic Recovery.CoeffKernel
namespace LineEndFree
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def checked (i:Nat) : Bool := checkWord true CoeffEndS.den WordTopology.long[i]! WordTopology.orb[i]! CoeffEndS.coef CoeffEndQ.coef

theorem wl : chunkWidth 48 WordTopology.longChunks.toList=true := by decide +kernel
theorem wo : chunkWidth 48 WordTopology.orbChunks.toList=true := by decide +kernel
def quick (i:Nat) := Recovery.FastJoin.word true CoeffEndS.den (chunkGet WordTopology.longChunks i) (chunkGet WordTopology.orbChunks i) (chunkGet CoeffEndS.coefChunks) (chunkGet CoeffEndQ.coefChunks)
theorem same (i:Nat) : checked i=quick i := by
  change checkWord true CoeffEndS.den (flat WordTopology.longChunks)[i]! (flat WordTopology.orbChunks)[i]! (flat CoeffEndS.coefChunks) (flat CoeffEndQ.coefChunks)=_
  rw [to_chunk _ wl,to_chunk _ wo,word_sound _ _ _ _ _ _ FreeEndS.cw FreeEndQ.cw]
  rfl
#print axioms same
end LineEndFree
