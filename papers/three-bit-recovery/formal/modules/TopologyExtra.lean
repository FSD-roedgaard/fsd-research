import WordTopologyAudit
import TopologySymmetry
open Recovery.CoeffKernel Recovery.TopologyAdapter Recovery.TopologyHeaders Recovery.TopologySymmetry
namespace WordTopology
def orbColumn (j:Nat) := (List.range 3070).map (fun i=>(orb[i]!)[j]!)
theorem distinctWords : long.toList.Nodup:=by rw [longWords];exact distinctEnumeration _
theorem allSort (g:Fin 6) : (orbColumn g.val).mergeSort (· ≤ ·)=List.range 3070:=by
  apply columns long orb longSize firstWords.1 firstOrbit longWords _ g
  intro k hk
  have h:=eachLabel ⟨k,hk⟩
  simp only [checkIndex,Bool.and_eq_true] at h
  exact h.1
theorem sort0 : (orbColumn 0).mergeSort (· ≤ ·)=List.range 3070 := allSort 0
theorem sort1 : (orbColumn 1).mergeSort (· ≤ ·)=List.range 3070 := allSort 1
theorem sort2 : (orbColumn 2).mergeSort (· ≤ ·)=List.range 3070 := allSort 2
theorem sort3 : (orbColumn 3).mergeSort (· ≤ ·)=List.range 3070 := allSort 3
theorem sort4 : (orbColumn 4).mergeSort (· ≤ ·)=List.range 3070 := allSort 4
theorem sort5 : (orbColumn 5).mergeSort (· ≤ ·)=List.range 3070 := allSort 5
#print axioms distinctWords
#print axioms allSort
end WordTopology
