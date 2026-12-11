import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SpectralLocalization

theorem trimRank {N l m d : ℕ} (hm : m ≤ N*l) (hrank : d+l=m)
    (hN : 0 < N) : d ≤ (N-1)*l := by
  cases N with
  | zero => contradiction
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.succ_mul] at *
    omega

theorem coneFromDensity {E m N s v : ℝ} (hE : 0 < E) (hm : 0 < m)
    (hN : 0 < N) (hv : 0 ≤ v) (htrim : m ≤ N*E)
    (hpgm : E ≤ 2*s - 2*v/m) :
    E ≤ s + Real.sqrt (s^2-2*v/N) := by
  have hNE : 0 < N*E := mul_pos hN hE
  have hfrac : 2*v/(N*E) ≤ 2*v/m :=
    div_le_div_of_nonneg_left (by positivity) hm htrim
  have he : 2*v/(N*E) ≤ 2*s-E := by linarith
  have hc := (div_le_iff₀ hNE).1 he
  have hq : (E-s)^2 ≤ s^2-2*v/N := by
    have hq' : 2*v/N ≤ s^2-(E-s)^2 := by
      apply (div_le_iff₀ hN).2
      nlinarith
    linarith
  have hnon : 0 ≤ s^2-2*v/N := le_trans (sq_nonneg _) hq
  nlinarith [Real.sq_sqrt hnon,Real.sqrt_nonneg (s^2-2*v/N)]

theorem strictFactor {k : ℝ} (h : 0 < k) : 1 + Real.sqrt (1-k) < 2 := by
  by_cases hz : 0 ≤ 1-k
  · nlinarith [Real.sq_sqrt hz,Real.sqrt_nonneg (1-k)]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz)]
    norm_num

#print axioms trimRank
#print axioms coneFromDensity
#print axioms strictFactor
open scoped BigOperators
noncomputable section

/-- For any finite synthesis map, trim each coefficient space to the projection of its
kernel. All dependencies survive and the new physical span has rank at most (N-1)l. -/
theorem localizedKernel {𝕜 I H : Type*} [Field 𝕜] [Fintype I] [Nonempty I]
    [AddCommGroup H] [Module 𝕜 H]
    {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, FiniteDimensional 𝕜 (X i)]
    (V : (∀ i, X i) →ₗ[𝕜] H) :
    ∃ (B : ∀ i, Submodule 𝕜 (X i))
      (J : (∀ i, B i) →ₗ[𝕜] (∀ i, X i)),
      (∀ z i, J z i = (z i : X i)) ∧
      Module.finrank 𝕜 (LinearMap.ker (V.comp J)) = Module.finrank 𝕜 (LinearMap.ker V) ∧
      Module.finrank 𝕜 (∀ i, B i) ≤ Fintype.card I * Module.finrank 𝕜 (LinearMap.ker V) ∧
      Module.finrank 𝕜 (LinearMap.range (V.comp J)) ≤
        (Fintype.card I - 1)*Module.finrank 𝕜 (LinearMap.ker V) := by
  classical
  let K := LinearMap.ker V
  let p (i : I) := (LinearMap.proj i : (∀ i, X i) →ₗ[𝕜] X i).comp K.subtype
  let B (i : I) := LinearMap.range (p i)
  let J : (∀ i, B i) →ₗ[𝕜] (∀ i, X i) :=
    LinearMap.pi (fun i => (B i).subtype.comp (LinearMap.proj i))
  let U : K →ₗ[𝕜] (∀ i, B i) := LinearMap.pi fun i => (p i).rangeRestrict
  let L := LinearMap.ker (V.comp J)
  have hJU (z : K) : J (U z) = (z : ∀ i, X i) := rfl
  have hLU (z : K) : U z ∈ L := by
    change V (J (U z)) = 0
    rw [hJU]
    exact z.property
  let A := U.codRestrict L hLU
  let D : L →ₗ[𝕜] K := (J.comp L.subtype).codRestrict K (by
    intro z
    exact z.property)
  have hA : Function.Injective A := by
    intro x y he
    apply Subtype.ext
    exact congrArg (fun w : L => J w.val) he
  have hD : Function.Injective D := by
    intro x y he
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun z : K => z.val i) he
  have hk : Module.finrank 𝕜 L = Module.finrank 𝕜 K :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hD)
      (LinearMap.finrank_le_finrank_of_injective hA)
  have hdim : Module.finrank 𝕜 (∀ i, B i) ≤
      Fintype.card I * Module.finrank 𝕜 K := by
    rw [Module.finrank_pi_fintype]
    calc
      _ ≤ ∑ _ : I, Module.finrank 𝕜 K :=
        Finset.sum_le_sum fun i _ => LinearMap.finrank_range_le (p i)
      _ = _ := by simp
  refine ⟨B, J, fun _ _ => rfl, hk, hdim, ?_⟩
  apply trimRank hdim _ Fintype.card_pos
  have h := (V.comp J).finrank_range_add_finrank_ker
  change Module.finrank 𝕜 (LinearMap.range (V.comp J)) + Module.finrank 𝕜 L = _ at h
  rwa [hk] at h

#print axioms localizedKernel
end

end SpectralLocalization
