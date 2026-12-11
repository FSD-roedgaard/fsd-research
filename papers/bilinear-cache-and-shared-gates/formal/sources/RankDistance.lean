import FieldWitness
noncomputable section
open BigOperators
namespace C03Field
variable {F X Y : Type} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

abbrev Bil (F X Y : Type) [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] := X →ₗ[F] Y →ₗ[F] F
def ev (D : Bil F X Y) (z : X × Y) : F := D z.1 z.2
def mixed (D : Bil F X Y) (a : X →ₗ[F] F) (b : Y →ₗ[F] F) (c : F) (z : X × Y) : F :=
    D z.1 z.2 + a z.1 + b z.2 + c

/-- Complete free input span for a physical bank spanning W, raw access and constants. -/
def start (W : Submodule F (Bil F X Y)) : Submodule F (X × Y → F) where
  carrier := {f | ∃ D ∈ W, ∃ a b c, f = mixed D a b c}
  zero_mem' := ⟨0,W.zero_mem,0,0,0,by ext; simp [mixed]⟩
  add_mem' := by
    rintro _ _ ⟨D,hD,a,b,c,rfl⟩ ⟨E,hE,u,v,d,rfl⟩
    refine ⟨D+E,W.add_mem hD hE,a+u,b+v,c+d,?_⟩
    ext z; simp only [Pi.add_apply,mixed,LinearMap.add_apply]; ring
  smul_mem' := by
    rintro t _ ⟨D,hD,a,b,c,rfl⟩
    refine ⟨t • D,W.smul_mem t hD,t • a,t • b,t*c,?_⟩
    ext z; simp only [Pi.smul_apply,mixed,LinearMap.smul_apply,smul_eq_mul]; ring

theorem start_const (W : Submodule F (Bil F X Y)) (c : F) :
    (fun _ : X × Y => c) ∈ start W := ⟨0,W.zero_mem,0,0,c,by ext; simp [mixed]⟩

variable [Fintype F] [Fintype X] [Fintype Y]

omit [Fintype F] in
theorem lin_orth (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (l : Y →ₗ[F] F) [Decidable (l=0)] :
    ∑ y, ψ (l y) = if l = 0 then (Fintype.card Y : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · have hn : ∃ u, l u ≠ 0 := by
      by_contra! hc
      exact h (LinearMap.ext (fun y => hc y))
    obtain ⟨u,hu⟩ := hn
    obtain ⟨s,hs⟩ := AddChar.ne_one_iff.mp (hp (one_ne_zero : (1:F)≠0))
    have hψs : ψ s ≠ 1 := by simpa [AddChar.mulShift_apply] using hs
    apply AddChar.sum_eq_zero_of_ne_one (ψ := ψ.compAddMonoidHom l.toAddMonoidHom)
    apply AddChar.ne_one_iff.mpr
    refine ⟨(s/l u) • u,?_⟩
    simpa [div_mul_cancel₀ _ hu] using hψs

omit [Fintype F] [Fintype Y] in
theorem fiber_le (R : Bil F X Y) (v : Y →ₗ[F] F)
    [DecidablePred (fun x => R x = v)] :
    (Finset.univ.filter (fun x => R x = v)).card ≤ Nat.card (LinearMap.ker R) := by
  classical
  by_cases hex : ∃ x, R x = v
  · obtain ⟨t,ht⟩ := hex
    let A := Finset.univ.filter (fun x => R x = v)
    let j (x : A) : LinearMap.ker R := ⟨(x:X)-t, by
      have hx : R x = v := (Finset.mem_filter.mp x.property).2
      simp [LinearMap.mem_ker,map_sub,hx,ht]⟩
    have hj : Function.Injective j := by
      intro a b h
      apply Subtype.ext
      exact sub_left_inj.mp (congrArg Subtype.val h : (a:X)-t = (b:X)-t)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Fintype.card_le_of_injective j hj
  · simp only [not_exists] at hex
    simp [hex]

/-- Absolute bilinear character sum including both linear shifts and an arbitrary constant. -/
theorem bilinear_bound (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive)
    (M D : Bil F X Y) (a : X →ₗ[F] F) (b : Y →ₗ[F] F) (c : F) :
    ‖mass ψ (ev M) (mixed D a b c)‖ ≤ (Nat.card (LinearMap.ker (M-D)) : ℝ) * Fintype.card Y := by
  classical
  let R := M-D
  have inner (x : X) : ∑ y : Y, ψ (mixed D a b c (x,y)-ev M (x,y)) =
      ψ (a x+c) * (if R x = b then (Fintype.card Y : ℂ) else 0) := by
    have hz (y:Y) : mixed D a b c (x,y)-ev M (x,y) = (a x+c) + (b-R x) y := by
      simp [mixed,ev,R]; ring
    simp_rw [hz,AddChar.map_add_eq_mul,← Finset.mul_sum]
    rw [lin_orth ψ hp (b-R x),sub_eq_zero]; by_cases h : b = R x <;> simp [h,eq_comm]
  unfold mass
  rw [Fintype.sum_prod_type]
  simp_rw [inner]
  calc
    _ ≤ ∑ x : X, ‖ψ (a x+c) * (if R x=b then (Fintype.card Y : ℂ) else 0)‖ := norm_sum_le _ _
    _ = ∑ x : X, if R x=b then (Fintype.card Y : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
    _ = ((Finset.univ.filter (fun x => R x=b)).card : ℝ) * Fintype.card Y := by
      rw [← Finset.sum_filter]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_le R b) (by positivity)

variable [FiniteDimensional F X]
/-- A single character witness already forces the residual-rank bound. -/
theorem witness_rank_lower (W : Submodule F (Bil F X Y)) (M : Bil F X Y) {k : ℕ}
    (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive)
    (w : X × Y → F) (hw : w ∈ start W)
    (h : ‖mass ψ (ev M) (ev M)‖ ≤ (Fintype.card F : ℝ)^k * ‖mass ψ (ev M) w‖) :
    ∃ D ∈ W, Module.finrank F (LinearMap.range (M-D)) ≤ k := by
  classical
  obtain ⟨D,hD,a,b,c,rfl⟩ := hw
  refine ⟨D,hD,?_⟩
  have e := h.trans (mul_le_mul_of_nonneg_left (bilinear_bound ψ hp M D a b c) (by positivity))
  simp only [mass,sub_self,AddChar.map_zero_eq_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Complex.norm_natCast,Fintype.card_prod,Nat.cast_mul] at e
  simp only [norm_mul,Complex.norm_natCast] at e
  rw [← mul_assoc] at e
  have hY : (0:ℝ)< Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hcard := le_of_mul_le_mul_right e hY
  rw [Module.card_eq_pow_finrank (K := F) (V := X),Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, Nat.cast_pow,Nat.cast_pow,← pow_add] at hcard
  have hq : (1:ℝ)<Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hd := (pow_le_pow_iff_right₀ hq).mp hcard
  have he := LinearMap.finrank_range_add_finrank_ker (M-D)
  omega

/-- Necessity with actual unrestricted field multiplication wires. -/
theorem rank_lower (W : Submodule F (Bil F X Y)) (M : Bil F X Y) {k}
    (run : Run (start W) k (ev M)) :
    ∃ D ∈ W, Module.finrank F (LinearMap.range (M-D)) ≤ k := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  obtain ⟨w,hw,h⟩ := run_witness ψ hp (ev M) run (start_const W)
  exact witness_rank_lower W M ψ hp w hw h

#print axioms rank_lower
end C03Field
