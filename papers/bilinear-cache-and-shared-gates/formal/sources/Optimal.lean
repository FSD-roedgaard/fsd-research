import Circuit

noncomputable section
namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {F I T : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
variable [Fintype T] [DecidableEq T]

def xy (i : I) (z : Pairs I F) : F := z.1 i * z.2 i

def bank (J : Finset I) : Set (Pairs I F→F) :=
  {w | ∃ l m c, ∃ d : I→F, ∀ z, w z = affine l m c z + ∑ i ∈ J, d i*xy i z}

theorem free_sub (J : Finset I) : (free : Set (Pairs I F→F)) ⊆ bank J := by
  rintro u ⟨l,m,c,rfl⟩
  exact ⟨l,m,c,0,by simp⟩

theorem bank_ext {J : Finset I} {i : I} (hi : i ∉ J) :
    bank (F:=F) (insert i J) ⊆ extend (bank J) (xy i) := by
  rintro w ⟨l,m,c,d,h⟩
  let u (z : Pairs I F) := affine l m c z + ∑ j ∈ J, d j*xy j z
  exact ⟨u,⟨l,m,c,d,fun _ => rfl⟩,d i,fun z => by rw [h z,Finset.sum_insert hi]; dsimp [u]; abel⟩

theorem shared_mono {S S' : Set (Pairs I F→F)} {k} {w : Pairs I F→T→F}
    (h : Shared S k w) (hs : S ⊆ S') : Shared S' k w := by
  induction h generalizing S' with
  | read hw => exact Shared.read fun j => hs (hw j)
  | multiply hu hv _ ih =>
    exact Shared.multiply (hs hu) (hs hv) (ih (fun _ ⟨p,hp,d,hd⟩ => ⟨p,hs hp,d,hd⟩))

theorem install (J : Finset I) {k} {w : Pairs I F→T→F} (h : Shared (bank J) k w) :
    Shared free (k+J.card) w := by
  classical
  induction J using Finset.induction_on generalizing k with
  | empty =>
    apply shared_mono (by simpa using h : Shared (bank ∅) (k+(∅ : Finset I).card) w)
    rintro u ⟨l,m,c,d,hu⟩
    exact ⟨l,m,c,funext fun z => by simpa using hu z⟩
  | @insert i J hi ih =>
    let x : Pairs I F → F := fun z=>z.1 i
    let y : Pairs I F → F := fun z=>z.2 i
    have hx : x ∈ bank J := free_sub _ ⟨LinearMap.proj i,0,0,by ext z; simp [x,affine]⟩
    have hy : y ∈ bank J := free_sub _ ⟨0,LinearMap.proj i,0,by ext z; simp [y,affine]⟩
    have child : Shared (extend (bank J) (x*y)) k w := shared_mono h (bank_ext hi)
    simpa [Finset.card_insert_of_not_mem hi,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (Shared.multiply hx hy child)

def selected (C : I→T→F) (J : Finset I) (z : Pairs I F) : T→F := ∑ i ∈ J, xy i z • C i

theorem actual_coordinate_circuit (C : I→T→F) (J : Finset I) :
    Shared free J.card (selected C J) := by
  have h : Shared (bank J) 0 (selected C J) := Shared.read fun j =>
    ⟨0,0,0,fun i=>C i j,fun z=> by simp [selected,affine,Finset.sum_apply,mul_comm]⟩
  simpa using install J h

def identityFeature (_ : I) (x : F) := x

def weightSum (C : I→T→F) (J : Finset I) : ℕ :=
  ∑ v : T→F, capProduct (dotL v) C J (fun _ => 1)

theorem coordinate_hits (C : I→T→F) (J : Finset I) :
    countHits Finset.univ (exactTarget identityFeature C) (selected C J) * Fintype.card (T→F) =
       Fintype.card (Raw I F)*weightSum C J := by
  classical
  let f : I→F→F := identityFeature
  have val (z : Pairs I F) : exactTarget f C z =
      selected C J z + remain f C J 0 z.1 z.2 := by
    have clean : remain f C J 0 z.1 z.2 = ∑ i ∈ Jᶜ, xy i z • C i := by
      have cf : Jᶜ = Finset.univ.filter (fun j => j ∉ J) := by ext; simp
      rw [remain,combine_apply,cf,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ J <;> simp [hi,xy,f,identityFeature,smul_smul,mul_comm]
    rw [clean,selected,Finset.sum_add_sum_compl]
    simp [exactTarget,output,yLinear,f,identityFeature,xy,LinearMap.sum_apply,smul_smul,mul_comm]
  have same : countHits Finset.univ (exactTarget f C) (selected C J) =
      hits (fun z : Pairs I F => remain f C J 0 z.1 z.2) := by
    unfold countHits hits
    congr 1
    ext z
    simp [val]
  have co : counts f 0 = fun _ => 1 := by
    funext i
    simp [counts,f,identityFeature,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [same]
  simpa [weightSum,co] using remain_hits f C J 0


/-- An actual coordinate program with at most K shared products maximizes
    uniform joint correctness over *all* affine/multiplication circuits. -/
theorem optimal_joint_circuit (C : I→T→F) (K : ℕ) :
    ∃ J : Finset I, J.card ≤ K ∧ Shared free J.card (selected C J) ∧
      (∀ U : Finset I, U.card ≤ K → weightSum C U ≤ weightSum C J) ∧
      ∀ (k : ℕ) (w : Pairs I F→T→F), k ≤ K → Shared free k w →
        countHits Finset.univ (exactTarget identityFeature C) w ≤
        countHits Finset.univ (exactTarget identityFeature C) (selected C J) := by
  classical
  let allowed := (Finset.univ : Finset (Finset I)).filter (fun U => U.card≤K)
  have non : allowed.Nonempty := ⟨∅,by simp [allowed]⟩
  obtain ⟨J,hJ,hmax⟩ := Finset.exists_max_image allowed (weightSum C) non
  have best (U : Finset I) (hU : U.card≤K) := hmax U (by simpa [allowed] using hU)
  refine ⟨J,(Finset.mem_filter.mp hJ).2,actual_coordinate_circuit C J,best,?_⟩
  intro k w hk prog
  have cap (i : I) (t : F) : Nat.card {v : F // identityFeature i v=t} ≤ 1 := by
    simp [identityFeature,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have whole : represents ([] : List (Eqn I F)) 0 0 Finset.univ := by
    simp [represents,holds]
  have affineStart : affineOn (free : Set (Pairs I F→F)) Finset.univ := by
    rintro u ⟨l,m,c,rfl⟩
    exact ⟨l,m,c,fun _ _ => rfl⟩
  have H := shared_on identityFeature C (fun _ => 1) cap prog K (weightSum C J) best
      [] 0 0 Finset.univ whole affineStart (by simpa using hk)
  have heq : (Finset.univ : Finset (Pairs I F)).card * weightSum C J =
      countHits Finset.univ (exactTarget identityFeature C) (selected C J) *
        Fintype.card (T→F) * Fintype.card (Raw I F) := by
    rw [coordinate_hits,Finset.card_univ,Fintype.card_prod]
    ring
  rw [heq] at H
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right H Fintype.card_pos) Fintype.card_pos

#print axioms coordinate_hits
#print axioms optimal_joint_circuit
end C04Geometry
