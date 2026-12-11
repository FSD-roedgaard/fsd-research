import SymbolicWords

namespace Recovery.TopologyAdapter
open Recovery.CoeffKernel
set_option linter.unnecessarySimpa false

private theorem sortedPermRange {n:ℕ} {l:List ℕ} (p:l.Perm (List.range n)) : l.mergeSort (· ≤ ·)=List.range n := by
  letI : IsAntisymm ℕ (fun a b=>a≤b) := ⟨fun _ _=>Nat.le_antisymm⟩
  apply List.eq_of_perm_of_sorted (r:= (· ≤ ·)) ((List.mergeSort_perm l (· ≤ ·)).trans p)
  · have z:=List.sorted_mergeSort (le:=fun a b:ℕ=>decide (a≤b)) (by simp; omega) (by simp;omega) l
    simpa using z
  · exact List.pairwise_lt_range.imp (fun z=>Nat.le_of_lt z)

theorem indexColumn (long:Array (List ℕ)) (n:ℕ) (hn:long.size=n) (hp:0<n)
    (nodup:long.toList.Nodup) (nil:long[0]! = [])
    (idx:ℕ→ℕ) (inv:ℕ→ℕ) (zero:idx 0<n)
    (acts:∀ k, k<n → (long[idx k]!).map inv=long[k]!) :
    ((List.range n).map idx).mergeSort (· ≤ ·)=List.range n := by
  have injKey (k j:ℕ) (hk:k<n) (hj:j<n) (q:long[k]! = long[j]!) : k=j := by
    let i : Fin long.toList.length:=⟨k,by simpa [hn] using hk⟩
    let l : Fin long.toList.length:=⟨j,by simpa [hn] using hj⟩
    have il : i=l:=by
      apply List.nodup_iff_injective_get.mp nodup
      simpa only [i,l,List.get_eq_getElem,Array.getElem_toList,getElem!_pos long k (by omega),getElem!_pos long j (by omega)] using q
    exact congrArg Fin.val il
  have iw (k:ℕ) (hk:k<n) : idx k<n := by
    apply Classical.byContradiction
    intro h
    have u:=acts k hk
    have hbad:¬idx k<long.size:=by rw [hn];exact h
    rw [getElem!_neg long (idx k) hbad] at u
    have nilk:[] = long[k]!:=u
    have k0:=injKey k 0 hk hp (nilk.symm.trans nil.symm)
    exact h (k0.symm ▸ zero)
  have inj (k j:ℕ) (hk:k<n) (hj:j<n) (e:idx k=idx j):k=j:=by
    apply injKey k j hk hj
    rw [←acts k hk,←acts j hj,e]
  let f:Fin n→Fin n := fun i=>⟨idx i.val,iw i.val i.isLt⟩
  have fi:Function.Injective f := fun i j e=>Fin.ext (inj i.val j.val i.isLt j.isLt (congrArg Fin.val e))
  have sur:=Finite.injective_iff_surjective.mp fi
  apply sortedPermRange
  have nd:((List.range n).map idx).Nodup := List.nodup_range.map_on (fun i hi j hj=>inj i j (List.mem_range.mp hi) (List.mem_range.mp hj))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro a
  constructor
  · intro ha;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha;exact List.mem_range.mpr (iw j (List.mem_range.mp hj))
  · intro ha;obtain ⟨j,hj⟩:=sur ⟨a,List.mem_range.mp ha⟩
    exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,congrArg Fin.val hj⟩

#print axioms indexColumn
end Recovery.TopologyAdapter
