import TopologyAdapter

namespace Recovery.TopologyAdapter
open Recovery.CoeffKernel Recovery.FiberBridge

theorem range_finVal (m:ℕ) : (List.finRange m).map Fin.val=List.range m := by
  apply List.ext_getElem (by simp);intro k _ _;simp

theorem rowMajor (n:ℕ) : (allPairs n).map (code n)=List.range (n*n) := by
  have recu (m:ℕ): (List.range m).flatMap (fun i=>(List.range n).map (fun j=>n*i+j))=List.range (n*m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ,List.flatMap_append,ih,Nat.mul_succ,List.range_add];simp
  rw [allPairs,List.map_flatMap,←recu n,←range_finVal n,List.flatMap_map]
  simp only [List.map_map,Function.comp_def,code]

theorem layerDigits (m:ℕ) (w:List ℕ) (h:w∈layers m) : ∀a∈w,a<3 := by
  induction m generalizing w with
  | zero => simp [layers] at h;subst w;simp
  | succ m ih =>
    obtain ⟨u,hu,hz⟩:=List.mem_flatMap.mp h
    obtain ⟨j,hj,he⟩:=List.mem_filterMap.mp hz
    by_cases b:u.getLast?=some j
    · simp [b] at he
    · simp [b] at he
      subst w
      intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact ih u hu a h
      · have aj:a=j:=by simpa using h
        subst a
        simp at hj;omega

theorem wordListDigits (m:ℕ) (w:List ℕ) (h:w∈wordList m) : ∀a∈w,a<3 := by
  obtain ⟨j,_,hw⟩:=List.mem_flatMap.mp h
  exact layerDigits j w hw

#print axioms rowMajor
#print axioms wordListDigits
end Recovery.TopologyAdapter
