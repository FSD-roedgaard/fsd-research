import TopologyAlgebra
import SymbolicPermutation

namespace Recovery.TopologyAdapter
open Recovery.CoeffKernel

 
theorem pairVolume (keys:List ℕ) (w:ℕ→List ℕ) (fiber:ℕ→List (ℕ×ℕ))
    (distinct:(keys.map w).Nodup) (uk:keys.Nodup)
    (each:∀k∈keys,((fiber k).map (code 94)).Nodup)
    (grouped:∀k∈keys,∀p∈fiber k,p.1<94 ∧ p.2<94 ∧ reduced (w p.1) (w p.2)=w k)
    (volume:(keys.flatMap (fun k=>(fiber k).map (code 94))).length=94*94) :
    (keys.flatMap (fun k=>(fiber k).map (code 94))).mergeSort (· ≤ ·)=List.range (94*94) := by
  let xs:=keys.flatMap (fun k=>(fiber k).map (code 94))
  have nd:xs.Nodup:=by
    apply List.nodup_flatMap.mpr
    refine ⟨each,?_⟩
    apply uk.imp_of_mem
    intro i j hi hj ne x hx hy
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    obtain ⟨b,hb,eq⟩:=List.mem_map.mp hy
    obtain ⟨ai,aj,aa⟩:=grouped i hi a ha
    obtain ⟨bi,bj,bb⟩:=grouped j hj b hb
    have eqp:b=a:=by apply Prod.ext <;> dsimp [code] at * <;> omega
    subst b
    exact ne ((List.nodup_map_iff_inj_on uk).mp distinct i hi j hj (aa.symm.trans bb))
  have sub : xs.toFinset ⊆ (List.range (94*94)).toFinset := by
    intro x hx
    obtain ⟨k,hk,h⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    obtain ⟨a,b,_⟩:=grouped k hk p hp
    apply List.mem_toFinset.mpr;apply List.mem_range.mpr;dsimp [code];omega
  have cover:xs.Perm (List.range (94*94)):=by
    apply List.perm_of_nodup_nodup_toFinset_eq nd List.nodup_range
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    exact volume.ge
  letI : IsAntisymm ℕ (fun a b=>a≤b) := ⟨fun _ _=>Nat.le_antisymm⟩
  apply List.eq_of_perm_of_sorted (r:= (· ≤ ·)) ((List.mergeSort_perm xs (· ≤ ·)).trans cover)
  · have z:=List.sorted_mergeSort (le:=fun a b:ℕ=>decide (a≤b)) (by simp;omega) (by simp;omega) xs
    simpa using z
  · exact List.pairwise_lt_range.imp (fun h=>Nat.le_of_lt h)

#print axioms pairVolume
end Recovery.TopologyAdapter
