import TopologyAlgebra

namespace Recovery.TopologyAdapter
open Recovery.CoeffKernel

private def offspring (w:List ℕ) := ([0,1,2]:List ℕ).filterMap (fun i=>if w.getLast?=some i then none else some (w++[i]))

private theorem in_offspring {u w:List ℕ} (h:w∈offspring u) : ∃i,w=u++[i] := by
  obtain ⟨i,_,hz⟩:=List.mem_filterMap.mp h
  by_cases b:u.getLast?=some i
  · simp [b] at hz
  · exact ⟨i,(by simpa [b] using hz.symm)⟩

private theorem unique_offspring (w:List ℕ) : (offspring w).Nodup := by
  apply List.Nodup.filterMap _ (by decide : ([0,1,2]:List ℕ).Nodup)
  intro i j z h h'
  split at h <;> simp_all
  simpa using List.append_inj_right (h.trans h'.2.symm) rfl

private theorem layer_length (n:ℕ) {w:List ℕ} (h:w∈layers n) : w.length=n := by
  induction n generalizing w with
  | zero=>simp [layers] at h;subst w;rfl
  | succ n ih=>
    obtain ⟨u,hu,he⟩:=List.mem_flatMap.mp h
    obtain ⟨i,rfl⟩:=in_offspring he
    simp [ih hu]

theorem unique_layer (n:ℕ) : (layers n).Nodup := by
  induction n with
  | zero=> simp [layers]
  | succ n ih=>
    change ((layers n).flatMap offspring).Nodup
    apply List.nodup_flatMap.mpr
    refine ⟨fun a _=>unique_offspring a, ?_⟩
    apply ih.imp_of_mem
    intro u v hu hv ne
    intro z hz h
    obtain ⟨i,rz⟩:=in_offspring hz
    obtain ⟨j,rz'⟩:=in_offspring h
    have hlen:u.length=v.length := (layer_length _ hu).trans (layer_length _ hv).symm
    exact ne (List.append_inj_left (rz.symm.trans rz') hlen)

theorem distinctEnumeration (n:ℕ) : (wordList n).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _=>unique_layer i,?_⟩
  apply (List.nodup_range (n:=n+1)).imp
  intro i j ij w hi hj
  exact ij ((layer_length _ hi).symm.trans (layer_length _ hj))

#print axioms distinctEnumeration
end Recovery.TopologyAdapter
