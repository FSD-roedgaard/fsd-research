import RankOptimal
noncomputable section
open BigOperators
open scoped ComplexConjugate
namespace C03Field
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
abbrev Tup (F : Type) (n : ℕ) := Fin n → F
def dotL (z : Tup F n) : Tup F n →ₗ[F] F := ∑ i, z i • LinearMap.proj i

omit [Fintype F] in
theorem dot_apply (z a : Tup F n) : dotL z a = ∑ i, z i*a i := by
  simp [dotL,LinearMap.sum_apply]

omit [Fintype F] in
theorem dot_zero_iff (z : Tup F n) : dotL z=0 ↔ z=0 := by
  classical
  constructor
  · intro h; funext i
    have e := DFunLike.congr_fun h (Pi.single i 1)
    simpa [dot_apply,Pi.single_apply, mul_ite] using e
  · rintro rfl; simp [dotL]

def spectrum (ψ : AddChar F ℂ) (g : Tup F n → F) (a : Tup F n) : ℂ :=
    ∑ z, ψ (g z-dotL z a)

theorem invert (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (g : Tup F n → F) (x : Tup F n) :
    ∑ a, spectrum ψ g a * ψ (dotL x a) = (Fintype.card (Tup F n) : ℂ) * ψ (g x) := by
  classical
  simp only [spectrum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have e (z a : Tup F n) : ψ (g z-dotL z a) * ψ (dotL x a) =
      ψ (g z) * ψ (dotL (x-z) a) := by
    rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    simp only [dot_apply,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]; ring
  simp_rw [e,← Finset.mul_sum,lin_orth ψ hp,dot_zero_iff,sub_eq_zero]
  simp [mul_ite,mul_comm]

theorem spectrum_energy (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (g : Tup F n → F) :
    ∑ a, ‖spectrum ψ g a‖^2 = (Fintype.card (Tup F n) : ℝ)^2 := by
  classical
  have hc (x:F) : conj (ψ x) = ψ (-x) := by
    rw [← Complex.inv_eq_conj (by simp),AddChar.map_neg_eq_inv]
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ a, spectrum ψ g a * conj (spectrum ψ g a) := by
      apply Finset.sum_congr rfl; intro a _
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; norm_cast
    _ = ∑ x : Tup F n, ψ (-(g x)) * ∑ a, spectrum ψ g a * ψ (dotL x a) := by
      conv_lhs =>
        enter [2,a,2]
        unfold spectrum
        rw [map_sum]
      simp_rw [Finset.mul_sum,hc,neg_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro a _
      ring
    _ = _ := by
      simp_rw [invert ψ hp,AddChar.map_neg_eq_inv]
      have h (x:Tup F n) : (ψ (g x))⁻¹ * ((Fintype.card (Tup F n):ℂ) * ψ (g x)) =
          Fintype.card (Tup F n) := by rw [mul_left_comm,inv_mul_cancel₀ (by
        intro he; have := ψ.norm_apply (g x); simp [he] at this),mul_one]
      simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two]

/-- ℓ1 bound for the unnormalized spectrum of any field-valued truth table. -/
theorem spectrum_l1 (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (g : Tup F n → F) :
    ∑ a, ‖spectrum ψ g a‖ ≤ Real.sqrt (Fintype.card (Tup F n)) * Fintype.card (Tup F n) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Tup F n => (1:ℝ))
    (fun a => ‖spectrum ψ g a‖)
  simpa [spectrum_energy ψ hp g] using h

#print axioms spectrum_l1
end C03Field
