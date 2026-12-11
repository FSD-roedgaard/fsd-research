import ChunkFacts
import WordTopologyData

namespace Recovery.TopologyHeaders
open WordTopology Recovery.TopologyAdapter
set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem longSize : long.size=3070 := by rw [long,chunkSum]; decide +kernel
theorem fibSize : fib.size=3070 := by rw [fib,chunkSum]; decide +kernel

theorem firstLong (k:Fin 4) : long[k.val]! = longChunks0[k.val]! := by
  apply chunkHead longChunks longChunks0 k.val (by have h:longChunks0.size=48:=rfl;rw [h];have:=k.isLt;omega)
  rfl

theorem firstWords : long[0]! = [] ∧ long[1]! = [0] ∧ long[2]! = [1] ∧ long[3]! = [2] :=
  ⟨firstLong 0,firstLong 1,firstLong 2,firstLong 3⟩

theorem firstOrbit : orb[0]! = [0,0,0,0,0,0] := by
  change (orbChunks.foldl (· ++ ·) #[])[0]! = _
  rw [chunkHead orbChunks orbChunks0 0 (by decide +kernel) (by rfl)]
  rfl

#print axioms longSize
#print axioms fibSize
#print axioms firstWords
#print axioms firstOrbit
end Recovery.TopologyHeaders
