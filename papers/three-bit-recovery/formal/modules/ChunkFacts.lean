import TopologyAdapter

namespace Recovery.TopologyAdapter

theorem chunkSum (c:Array (Array α)) : (c.foldl (· ++ ·) #[]).size=(c.toList.map Array.size).sum := by
  rw [←Array.foldl_toList]
  have h (l:List (Array α)) (a:Array α) : (l.foldl (· ++ ·) a).size=a.size+(l.map Array.size).sum := by
    induction l generalizing a with
    | nil=>simp
    | cons x xs ih=>simp only [List.foldl_cons,ih,Array.size_append,List.map_cons,List.sum_cons];omega
  simpa using h c.toList #[]

theorem chunkHead [Inhabited α] (c:Array (Array α)) (z:Array α) (k:ℕ) (hk:k<z.size)
    (head:c.toList=z::c.toList.tail) : (c.foldl (· ++ ·) #[])[k]! = z[k]! := by
  rw [←Array.foldl_toList,head,List.foldl_cons];simp only [Array.empty_append]
  have h (l:List (Array α)) (a:Array α) (ha:k<a.size) : (l.foldl (· ++ ·) a)[k]! = a[k]! := by
    induction l generalizing a with
    | nil=>rfl
    | cons x xs ih=>
      rw [List.foldl_cons,ih (a++x) (by simp;omega)]
      simp [getElem!_pos a k ha,getElem!_pos (a++x) k (by simp;omega),Array.getElem_append_left ha]
  exact h _ _ hk

#print axioms chunkSum
#print axioms chunkHead
end Recovery.TopologyAdapter
