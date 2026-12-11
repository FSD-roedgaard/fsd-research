import TableModel
noncomputable section
open BigOperators
namespace C03Field
variable {F X Y : Type} [Field F] [Fintype F]
variable [AddCommGroup X] [Module F X] [Fintype X] [FiniteDimensional F X]
variable [AddCommGroup Y] [Module F Y] [Fintype Y]

theorem table_corr (W : Submodule F (Bil F X Y)) (M : Bil F X Y)
    {s k d} {f : X × Y → F} (run : Tables s (start W) k f)
    (hd : ∀ D ∈ W, d ≤ Module.finrank F (LinearMap.range (M-D)))
    (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) :
    ‖mass ψ (ev M) f‖ * (Fintype.card F : ℝ)^d ≤
    (Fintype.card F : ℝ)^(s*k) * (Fintype.card X * Fintype.card Y) := by
  classical
  obtain ⟨w,⟨D,hD,a,b,c,rfl⟩,h⟩ := table_witness ψ hp (ev M) run
  have old := h.trans (mul_le_mul_of_nonneg_left (bilinear_bound ψ hp M D a b c) (by positivity))
  have hk : (Nat.card (LinearMap.ker (M-D)) : ℝ) * (Fintype.card F : ℝ)^d ≤ Fintype.card X := by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=X),
      Module.natCard_eq_pow_finrank (K := F),Nat.card_eq_fintype_card,
      Nat.cast_pow,Nat.cast_pow,← pow_add]
    apply pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos : (1:ℝ) ≤ Fintype.card F)
    have hh := LinearMap.finrank_range_add_finrank_ker (M-D)
    have := hd D hD
    omega
  calc
    _ ≤ ((Fintype.card F:ℝ)^(s*k) * (Nat.card (LinearMap.ker (M-D))*Fintype.card Y))
        * (Fintype.card F:ℝ)^d := mul_le_mul_of_nonneg_right old (by positivity)
    _ = (Fintype.card F:ℝ)^(s*k) *
        ((Nat.card (LinearMap.ker (M-D)) * (Fintype.card F:ℝ)^d)*Fintype.card Y) := by ring
    _ ≤ _ := by gcongr

def hits {Ω : Type} [Fintype Ω] (f g : Ω → F) : ℕ := by
  classical exact (Finset.univ.filter (fun x => f x=g x)).card

theorem all_freq {Ω : Type} [Fintype Ω] (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (t f : Ω → F) :
    ∑ v:F, mass (ψ.mulShift v) t f = (Fintype.card F:ℂ) * hits f t := by
  classical
  unfold mass hits
  rw [Finset.sum_comm]
  simp only [AddChar.mulShift_apply, AddChar.sum_mulShift _ hp, sub_eq_zero]
  simp only [Nat.cast_ite,Nat.cast_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- Exact integer-form upper bound for agreement on independent uniform raw
    words, for every actual circuit of k arbitrary 2s-input gates. -/
theorem table_agreement (W : Submodule F (Bil F X Y)) (M : Bil F X Y)
    {s k d} {f : X × Y → F} (run : Tables s (start W) k f)
    (hd : ∀ D ∈ W, d ≤ Module.finrank F (LinearMap.range (M-D))) :
    hits f (ev M) * Fintype.card F * Fintype.card F^d ≤
    (Fintype.card X * Fintype.card Y) *
    (Fintype.card F^d + (Fintype.card F-1)*Fintype.card F^(s*k)) := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let q := Fintype.card F
  let N := Fintype.card X * Fintype.card Y
  let H := hits f (ev M)
  let T := fun v => mass (ψ.mulShift v) (ev M) f
  have he : (H:ℝ)*(q:ℝ) ≤ ∑ v:F, ‖T v‖ := by
    have h := (norm_sum_le (Finset.univ : Finset F) T)
    rw [show (∑ v, T v) = (q:ℂ)*H from all_freq ψ hp (ev M) f,norm_mul,
      Complex.norm_natCast,Complex.norm_natCast,mul_comm] at h
    exact h
  have h0 : ‖T 0‖ = (N:ℝ) := by
    simp [T,mass,AddChar.mulShift_apply,N]
  have hx (v:F) (hv : v≠0) : ‖T v‖*(q:ℝ)^d ≤ (q:ℝ)^(s*k)*N := by
    simpa [T,q,N] using table_corr W M run hd (ψ.mulShift v) (AddChar.IsPrimitive.of_ne_one (hp hv))
  have hs : (∑ v:F, ‖T v‖)*(q:ℝ)^d ≤
      (N:ℝ)*((q:ℝ)^d + ((q-1:ℕ):ℝ)*(q:ℝ)^(s*k)) := by
    rw [Finset.sum_mul, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0),h0]
    calc
      _ ≤ (∑ _v ∈ (Finset.univ : Finset F).erase 0, (q:ℝ)^(s*k)*N) + N*(q:ℝ)^d :=
        add_le_add_right (Finset.sum_le_sum (fun v hv => hx v (Finset.mem_erase.mp hv).1)) _
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ (0:F)),
          Finset.card_univ,nsmul_eq_mul]
        change ((q-1:ℕ):ℝ)*((q:ℝ)^(s*k)*N)+N*(q:ℝ)^d=_
        ring
  have hh := (mul_le_mul_of_nonneg_right he (by positivity : 0≤(q:ℝ)^d)).trans hs
  exact_mod_cast hh

#print axioms table_agreement
end C03Field
