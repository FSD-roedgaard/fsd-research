import WordTopologyData
import ChunkLookup
import TopologyHeaders

namespace Recovery.FastTopology
open WordTopology Recovery.CoeffKernel Recovery.TopologyAdapter
set_option maxRecDepth 500000
set_option maxHeartbeats 0

def word (i:ℕ) := (longChunks[i/48]!)[i%48]!
def fiber (i:ℕ) := (fibChunks[i/48]!)[i%48]!
def orbit (i:ℕ) := (orbChunks[i/48]!)[i%48]!

theorem longWidth : chunkWidth 48 longChunks.toList=true:=by decide +kernel
theorem fibWidth : chunkWidth 48 fibChunks.toList=true:=by decide +kernel
theorem orbWidth : chunkWidth 48 orbChunks.toList=true:=by decide +kernel

theorem getWord (i:ℕ) : long[i]! = word i := chunkLookup 48 (by decide) longChunks longWidth i
theorem getFiber (i:ℕ) : fib[i]! = fiber i := chunkLookup 48 (by decide) fibChunks fibWidth i
theorem getOrbit (i:ℕ) : orb[i]! = orbit i := chunkLookup 48 (by decide) orbChunks orbWidth i

def check (i:ℕ) : Bool :=
  decide ((orbit i).map word = perms.map (fun p=>(word i).map (fun a=>p[a]!))) &&
  (fiber i).all (fun p=>p.1<94 && p.2<94 && decide (reduced (word p.1) (word p.2)=word i))

theorem check_eq (i:ℕ) :
    (checkPerm long[i]! long orb[i]! && (fib[i]!).all (fun p=>p.1<94 && p.2<94 && decide (reduced long[p.1]! long[p.2]! = long[i]!)))=check i := by
  simp only [check,checkPerm,getWord,getOrbit,getFiber]

#print axioms getWord
#print axioms check_eq
end Recovery.FastTopology
