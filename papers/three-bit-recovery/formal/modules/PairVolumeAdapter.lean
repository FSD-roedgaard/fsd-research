import PairVolume

namespace Recovery.TopologyAdapter
open Recovery.CoeffKernel

theorem packedCoverage (long : Array (List ℕ)) (fib:Array (List (ℕ×ℕ)))
    (hs:long.size=3070) (fs:fib.size=3070) (nd:long.toList.Nodup)
    (total:(fib.toList.map List.length).sum=94*94)
    (localCheck:fib.toList.all (fun f=>decide ((f.map (code 94)).Nodup))=true)
    (grouped:∀k, k<3070 →∀p∈fib[k]!,p.1<94 ∧ p.2<94 ∧ reduced long[p.1]! long[p.2]! = (long[k]!)) :
    (fib.toList.flatMap (fun f=>f.map (fun p=>94*p.1+p.2))).mergeSort (· ≤ ·) = List.range (94*94) := by
  let R:=List.range 3070
  have W: R.map (fun k=>long[k]!)=long.toList:=arrayKeys long _ hs
  have F: R.map (fun k=>fib[k]!)=fib.toList:=arrayKeys fib _ fs
  have d:(R.map (fun k=>long[k]!)).Nodup:=W ▸ nd
  have v:(R.flatMap (fun k=>(fib[k]!).map (code 94))).length=94*94:=by
    rw [List.length_flatMap];simp only [List.length_map]
    have z:R.map (fun k=>(fib[k]!).length)=fib.toList.map List.length:=by rw [←F,List.map_map];rfl
    exact (congrArg List.sum z).trans total
  have each (k:ℕ) (hk:k∈R) : ((fib[k]!).map (code 94)).Nodup := by
    have m:fib[k]!∈fib.toList:=F ▸ List.mem_map_of_mem hk
    exact of_decide_eq_true (List.all_eq_true.mp localCheck _ m)
  have q:=pairVolume R (fun k=>long[k]!) (fun k=>fib[k]!) d List.nodup_range each (fun k hk=>grouped k (List.mem_range.mp hk)) v
  rw [←F,List.flatMap_map]
  exact q

#print axioms packedCoverage
end Recovery.TopologyAdapter
