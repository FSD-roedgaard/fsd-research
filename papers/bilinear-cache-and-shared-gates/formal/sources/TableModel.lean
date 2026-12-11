import FourierGate
noncomputable section
open BigOperators
namespace C03Field
variable {F Ω : Type} [Field F] [Fintype F] [Fintype Ω]

/-- One arbitrary tabulated gate with 2s field-valued operands. Even s=0
    has a consistent interpretation as a constant gate. -/
inductive Tables (s : ℕ) : Submodule F (Ω → F) → ℕ → (Ω → F) → Prop where
  | free {S f} : f ∈ S → Tables s S 0 f
  | gate {S k f} (U : Fin (2*s) → Ω → F) (G : Tup F (2*s) → F) :
      (∀ i, U i ∈ S) → Tables s (grow S (fun x => G (fun i => U i x))) k f →
      Tables s S (k+1) f

theorem table_step (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (target : Ω → F)
    {s : ℕ} (S : Submodule F (Ω → F)) (U : Fin (2*s) → Ω → F) (G : Tup F (2*s) → F)
    (hU : ∀ i, U i ∈ S) {f} (hf : f ∈ grow S (fun x => G (fun i => U i x))) :
    ∃ w ∈ S, ‖mass ψ target f‖ ≤ (Fintype.card F : ℝ)^s * ‖mass ψ target w‖ := by
  classical
  obtain ⟨w,hw,d,rfl⟩ := hf
  let v (a : Tup F (2*s)) := w + ∑ i, (a i) • U i
  have hv (a) : v a ∈ S := S.add_mem hw (S.sum_mem (fun i _ => S.smul_mem _ (hU i)))
  let g := fun z : Tup F (2*s) => d * G z
  let N := Fintype.card (Tup F (2*s))
  have he : (N:ℂ) * mass ψ target (w+d • (fun x => G (fun i => U i x))) =
      ∑ a, spectrum ψ g a * mass ψ target (v a) := by
    unfold mass
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    let t : Tup F (2*s) := fun i => U i x
    have eqn (a) : v a x - target x = dotL t a + (w x-target x) := by
      simp only [v,t,dot_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_comm (a _)]; ring
    have re : (w+d • (fun x => G (fun i => U i x))) x-target x = g t + (w x-target x) := by
      change w x + d*G t - target x = d*G t + (w x-target x); ring
    simp_rw [eqn,re,AddChar.map_add_eq_mul,← mul_assoc,← Finset.sum_mul]
    rw [invert ψ hp]
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
      (fun a => ‖mass ψ target (v a)‖) Finset.univ_nonempty
  have hle : ‖∑ i, spectrum ψ g i * mass ψ target (v i)‖ ≤
      (Real.sqrt N * N) * ‖mass ψ target (v a)‖ := calc
    _ ≤ ∑ i, ‖spectrum ψ g i * mass ψ target (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖spectrum ψ g i‖ * ‖mass ψ target (v a)‖ :=
      Finset.sum_le_sum (fun i _ => by rw [norm_mul]; gcongr; exact ha i (by simp))
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (spectrum_l1 ψ hp g) (norm_nonneg _)
  have Nsq : (N:ℝ) = ((Fintype.card F:ℝ)^s)^2 := by
    simp [N,pow_mul,mul_comm 2 s]
  have root : Real.sqrt N = (Fintype.card F : ℝ)^s := by rw [Nsq,Real.sqrt_sq (by positivity)]
  refine ⟨v a,hv a,?_⟩
  rw [← he,norm_mul,Complex.norm_natCast,root,mul_comm _ (N:ℝ),mul_assoc] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Fintype.card_pos : (0:ℝ)<N)

theorem table_witness (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (target : Ω → F)
    {s S k f} (run : @Tables F Ω _ s S k f) :
    ∃ w ∈ S, ‖mass ψ target f‖ ≤ (Fintype.card F : ℝ)^(s*k) * ‖mass ψ target w‖ := by
  induction run with
  | free h => exact ⟨_,h,by simp⟩
  | @gate S k f U G hU _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨w,hw,hh⟩ := table_step ψ hp target S U G hU hz
    refine ⟨w,hw,h.trans ?_⟩
    rw [Nat.mul_succ,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

omit [Fintype F] [Fintype Ω] in
theorem run_to_binary {S k f} (h : @Run F Ω _ S k f) : Tables 1 S k f := by
  induction h with
  | affine hh => exact Tables.free hh
  | @gate S k f u v hu hv _ ih =>
    let U := fun i : Fin (2*1) => if i=0 then u else v
    let G := fun z : Tup F (2*1) => z 0 * z 1
    apply Tables.gate U G
    · intro i; dsimp [U]; split_ifs <;> assumption
    · simpa only [U,G,if_true,(by decide : (1:Fin (2*1))≠0),if_false] using ih

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [Fintype X] [Fintype Y] [FiniteDimensional F X]

theorem table_rank_lower (W : Submodule F (Bil F X Y)) (M : Bil F X Y) {s k}
    (run : Tables s (start W) k (ev M)) :
    ∃ D ∈ W, Module.finrank F (LinearMap.range (M-D)) ≤ s*k := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  obtain ⟨w,hw,h⟩ := table_witness ψ hp (ev M) run
  exact witness_rank_lower W M ψ hp w hw h

/-- Even arbitrary binary gates give exactly the same minimum count. -/
theorem rank_distance_binary_tables_iff (W : Submodule F (Bil F X Y)) (M : Bil F X Y) (k : ℕ) :
    (∃ j ≤ k, Tables 1 (start W) j (ev M)) ↔
    ∃ D ∈ W, Module.finrank F (LinearMap.range (M-D)) ≤ k := by
  constructor
  · rintro ⟨j,hj,run⟩
    obtain ⟨D,hD,hd⟩ := table_rank_lower W M run
    exact ⟨D,hD,(by simpa using hd : Module.finrank F (LinearMap.range (M-D)) ≤ j).trans hj⟩
  · intro h
    obtain ⟨j,hj,run⟩ := (rank_distance_iff W M k).2 h
    exact ⟨j,hj,run_to_binary run⟩

#print axioms table_witness
#print axioms table_rank_lower
#print axioms rank_distance_binary_tables_iff
end C03Field
