import TopologyHeaders
import SymbolicPermutation

namespace Recovery.TopologySymmetry
open Recovery.CoeffKernel Recovery.TopologyAdapter Recovery.TopologyHeaders WordTopology
set_option maxHeartbeats 0

theorem columns (long orb:Array (List ℕ)) (size:long.size=3070) (base:long[0]! = [])
    (orb0:orb[0]! = [0,0,0,0,0,0]) (enum:long.toList=wordList 10)
    (labels:∀k, k<3070→checkPerm long[k]! long orb[k]! = true)
    (g:Fin 6) : ((List.range 3070).map (fun k=>(orb[k]!)[g.val]!)).mergeSort (· ≤ ·) = List.range 3070 := by
  have nd:long.toList.Nodup:=enum ▸ distinctEnumeration _
  apply indexColumn long 3070 size (by decide) nd base (fun k=>(orb[k]!)[g.val]!) (backward g)
  · rw [orb0];fin_cases g <;> decide
  · intro k hk
    apply orbitWords _ long _ g (labels k hk)
    apply wordListDigits 10
    rw [←enum,←arrayKeys long 3070 size]
    exact List.mem_map_of_mem (List.mem_range.mpr hk)

#print axioms columns
end Recovery.TopologySymmetry
