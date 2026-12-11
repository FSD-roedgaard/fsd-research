import ConcreteAdapter
import TopologyExtra

namespace Recovery.ConcreteInstance
open Recovery Recovery.CoeffKernel Recovery.TopologyAdapter Recovery.FiberBridge WordTopology
open Recovery.TopologyHeaders

noncomputable def literalTopology : IndexedTopology := by
  have labels (k:ℕ) (hk:k∈ConcreteAdapter.keys) : ConcreteAdapter.checkedLabel long fib orb k=true := by
    change checkIndex k=true
    exact eachLabel ⟨k,List.mem_range.mp hk⟩
  have alphabet : long.toList.all (fun w=>w.all (fun i=>i<3))=true:=by
    apply List.all_eq_true.mpr;intro w hw
    apply List.all_eq_true.mpr;intro a ha
    rw [longWords] at hw;exact decide_eq_true (wordListDigits 10 w hw a ha)
  exact ConcreteAdapter.fromLiteralTables long fib orb longSize fibSize alphabet distinctWords
    firstWords labels pairCoverage (rowMajor 94) (fun r=>allSort r)

#print axioms literalTopology
end Recovery.ConcreteInstance
