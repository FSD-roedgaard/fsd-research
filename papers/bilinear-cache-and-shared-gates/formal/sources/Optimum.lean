import SharpProfile
noncomputable section
open BigOperators
namespace C03Field
variable {F Ω : Type} [Field F]

theorem grow_zero (S : Submodule F (Ω → F)) : grow S 0 = S := by
  apply le_antisymm _ (old_mem S 0)
  rintro f ⟨w,hw,d,rfl⟩; simpa using hw

theorem table_pad {S s j k f} (h : @Tables F Ω _ s S j f) (hj : j≤k) : Tables s S k f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply Tables.gate (fun _ => 0) (fun _ => 0)
    · exact fun _ => S.zero_mem
    · simpa only [show (fun _ : Ω => (0:F))=0 from rfl,grow_zero] using ih

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [FiniteDimensional F X]
omit [FiniteDimensional F X] in
theorem rank_exists (W : Submodule F (Bil F X Y)) (M : Bil F X Y) :
    ∃ r : ℕ, ∃ D ∈ W, Module.finrank F (LinearMap.range (M-D))=r :=
  ⟨_,0,W.zero_mem,rfl⟩

def distance (W : Submodule F (Bil F X Y)) (M : Bil F X Y) : ℕ := by
  classical exact Nat.find (rank_exists W M)

variable [Fintype F] [Fintype X] [Fintype Y]

/-- Exact optimal success probability, expressed without division as an
    integer count and an actual attaining circuit dominating every circuit
    in the budget. The bank, field, dimensions and gate tables are arbitrary. -/
theorem optimal_profile (W : Submodule F (Bil F X Y)) (M : Bil F X Y) (s k : ℕ) :
    let t := distance W M - s*k
    ∃ f, Tables s (start W) k f ∧
      hits f (ev M) * Fintype.card F * Fintype.card F^t =
        (Fintype.card X*Fintype.card Y)*(Fintype.card F^t+(Fintype.card F-1)) ∧
      ∀ j ≤ k, ∀ g, Tables s (start W) j g → hits g (ev M) ≤ hits f (ev M) := by
  classical
  let d := distance W M
  let z := s*k
  let t := d-z
  let N := Fintype.card X*Fintype.card Y
  let q := Fintype.card F
  have hq : 0<q := Fintype.card_pos
  obtain ⟨D,hD,hr⟩ : ∃ D∈W, Module.finrank F (LinearMap.range (M-D))=d := Nat.find_spec (rank_exists W M)
  have hd (C) (hC:C∈W) : d ≤ Module.finrank F (LinearMap.range (M-C)) :=
    Nat.find_min' (rank_exists W M) ⟨C,hC,rfl⟩
  obtain ⟨f,hf,he⟩ := profile_attained W M D hD s k
  rw [hr] at he
  refine ⟨f,hf,he,?_⟩
  intro j hj g hg
  change hits f (ev M)*q*q^t=N*(q^t+(q-1)) at he
  have upper : hits g (ev M)*q*q^t ≤ N*(q^t+(q-1)) := by
    by_cases small : d≤z
    · have ht : t=0 := Nat.sub_eq_zero_of_le small
      rw [ht,pow_zero,mul_one]
      have hn : hits g (ev M) ≤ N := by
        exact (Finset.card_filter_le _ _).trans_eq (by simp [N])
      rw [show 1+(q-1)=q by omega]
      exact Nat.mul_le_mul_right q hn
    · have h := table_agreement W M (table_pad hg hj) hd
      change hits g (ev M)*q*q^d ≤ N*(q^d+(q-1)*q^z) at h
      have de : d=t+z := by dsimp only [t]; omega
      rw [de,pow_add] at h
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hq : 0<q^z)
      calc
        _ = hits g (ev M)*q*(q^t*q^z) := by ring
        _ ≤ _ := h
        _ = _ := by ring
  rw [← he] at upper
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right upper (Nat.pow_pos hq)) hq

/-- The same profile is attainable with binary multiplication only. -/
theorem optimal_product_profile (W : Submodule F (Bil F X Y)) (M : Bil F X Y) (k : ℕ) :
    let t := distance W M - k
    ∃ j ≤ k, ∃ f, Run (start W) j f ∧
      hits f (ev M)*Fintype.card F*Fintype.card F^t =
        (Fintype.card X*Fintype.card Y)*(Fintype.card F^t+(Fintype.card F-1)) ∧
      ∀ i ≤ k, ∀ g, Run (start W) i g → hits g (ev M) ≤ hits f (ev M) := by
  classical
  obtain ⟨D,hD,hr⟩ : ∃ D∈W, Module.finrank F (LinearMap.range (M-D))=distance W M :=
    Nat.find_spec (rank_exists W M)
  obtain ⟨B,hB,eB⟩ := profile_attained_matrix W M D hD 1 k
  obtain ⟨f,_,ef,hf⟩ := optimal_profile W M 1 k
  simp only [one_mul,hr] at eB ef
  have eqn : hits f (ev M)=hits (ev B) (ev M) := by
    have e := ef.trans eB.symm
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos
      (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos Fintype.card_pos) e)
  obtain ⟨j,hj,run⟩ := (rank_distance_iff W B k).2
    ((rank_distance_binary_tables_iff W B k).1 ⟨k,le_rfl,hB⟩)
  refine ⟨j,hj,ev B,run,eB,?_⟩
  intro i hi g hg
  rw [← eqn]
  exact hf i hi g (run_to_binary hg)

#print axioms optimal_product_profile
#print axioms optimal_profile
end C03Field
