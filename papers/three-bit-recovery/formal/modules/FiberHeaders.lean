import FastTopology

namespace Recovery.TopologyHeaders
open WordTopology Recovery.TopologyAdapter
set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem totalPairs : (fib.toList.map List.length).sum=94*94 := by rw [fib,flatPieces];decide +kernel

theorem noFiberRepetitions : fib.toList.all (fun f=>decide ((f.map (code 94)).Nodup))=true := by rw [fib,flatPieces];decide +kernel

#print axioms totalPairs
#print axioms noFiberRepetitions
end Recovery.TopologyHeaders
