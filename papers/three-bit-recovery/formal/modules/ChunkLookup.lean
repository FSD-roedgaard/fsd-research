import ChunkFacts

namespace Recovery.TopologyAdapter

 
def chunkWidth (m:ℕ) : List (Array α) → Bool
  | []=>true
  | [a]=>decide (a.size≤m)
  | a::b::l=>decide (a.size=m) && chunkWidth m (b::l)

theorem flatPieces (c:Array (Array α)) : (c.foldl (· ++ ·) #[]).toList = c.toList.flatMap Array.toList := by
  rw [←Array.foldl_toList]
  have aux (l:List (Array α)) (a:Array α) : (l.foldl (· ++ ·) a).toList=a.toList++l.flatMap Array.toList := by
    induction l generalizing a with
    | nil=>simp
    | cons x xs ih=>simp only [List.foldl_cons,ih,Array.toList_append,List.flatMap_cons,List.append_assoc]
  simpa using aux c.toList #[]

theorem arrayListGet [Inhabited α] (a:Array α) (k:ℕ) : a.toList[k]! = a[k]! := by
  simpa only [Array.toArray_toList] using (List.getElem!_toArray (xs:=a.toList) (i:=k)).symm

private theorem appendLeft [Inhabited α] (a b:List α) (k:ℕ) (h:k<a.length) : (a++b)[k]! = a[k]! := by
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left h]

private theorem appendRight [Inhabited α] (a b:List α) (k:ℕ) (h:a.length≤k) : (a++b)[k]! = b[k-a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_right h]

private theorem listChunk [Inhabited α] (m:ℕ) (hm:0<m) (l:List (Array α)) (ok:chunkWidth m l=true) (k:ℕ) :
    (l.flatMap Array.toList)[k]! = (l[k/m]!)[k%m]! := by
  induction l generalizing k with
  | nil=>simp only [List.flatMap_nil,List.getElem!_nil];rfl
  | cons a l ih=>
    cases l with
    | nil=>
      have hsize:a.size≤m:=by simpa [chunkWidth] using ok
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      by_cases h:k<m
      · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,List.getElem!_cons_zero,arrayListGet]
      · have hkm:m≤k:=by omega
        rw [Nat.div_eq_sub_div hm hkm,List.getElem!_cons_succ,List.getElem!_nil,arrayListGet,getElem!_neg a k (by omega)]
        rfl
    | cons b tail=>
      have h: a.size=m ∧ chunkWidth m (b::tail)=true:=by simpa only [chunkWidth,Bool.and_eq_true,decide_eq_true_eq] using ok
      rw [List.flatMap_cons]
      by_cases hk:k<m
      · rw [appendLeft _ _ _ (by simpa [h.1] using hk),Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk,List.getElem!_cons_zero,arrayListGet]
      · have hkm:m≤k:=by omega
        rw [appendRight _ _ _ (by simpa [h.1] using hkm),Array.length_toList,h.1,ih h.2,
          Nat.div_eq_sub_div hm hkm,Nat.mod_eq_sub_mod hkm,List.getElem!_cons_succ]

theorem chunkLookup [Inhabited α] (m:ℕ) (hm:0<m) (c:Array (Array α))
    (width:chunkWidth m c.toList=true) (k:ℕ) :
    (c.foldl (· ++ ·) #[])[k]! = (c[k/m]!)[k%m]! := by
  rw [←arrayListGet (c.foldl (· ++ ·) #[]) k,flatPieces,listChunk m hm _ width,arrayListGet]

#print axioms chunkLookup
end Recovery.TopologyAdapter
