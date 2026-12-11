import FastTopology
namespace WordTopology
open Recovery.TopologyAdapter Recovery.CoeffKernel
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem longWords : long.toList=wordList 10:=by rw [long,flatPieces];decide +kernel
theorem shortWords : long.toList.take 94=wordList 5:=by rw [longWords];decide +kernel
#print axioms longWords
#print axioms shortWords
end WordTopology
