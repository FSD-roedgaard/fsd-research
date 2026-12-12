import Smoothing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Convexity of symmetric averages as a function of the squared displacement.
    Only derivatives at interior points are used. -/
namespace C06Local
open Set
noncomputable section

def radial (f : ℝ → ℝ) (t u : ℝ) : ℝ :=
  (f (t + Real.sqrt u) + f (t - Real.sqrt u))/2

theorem radial_sq (f : ℝ → ℝ) (t x : ℝ) :
    radial f t (x^2) = (f (t+x)+f (t-x))/2 := by
  unfold radial
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem diff_convex (f g h : ℝ → ℝ) (t L : ℝ) (cf : Continuous f)
    (hf : ∀ y ∈ Ioo (t-L) (t+L), HasDerivAt f (g y) y)
    (hg : ∀ y ∈ Ioo (t-L) (t+L), HasDerivAt g (h y) y)
    (hh : ∀ x ∈ Ioo 0 L, h (t-x) ≤ h (t+x)) :
    ConvexOn ℝ (Icc 0 L) (fun x ↦ f (t+x)-f (t-x)) := by
  have hmem : ∀ x ∈ interior (Icc 0 L), t+x ∈ Ioo (t-L) (t+L) ∧ t-x ∈ Ioo (t-L) (t+L) := by
    rw [interior_Icc]
    rintro x ⟨hx,hz⟩
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x ↦ g (t+x)+g (t-x)) (f'' := fun x ↦ h (t+x)-h (t-x)) ?_ ?_ ?_ ?_
  · exact ((cf.comp (continuous_const.add continuous_id)).sub
      (cf.comp (continuous_const.sub continuous_id))).continuousOn
  · intro x hx
    obtain ⟨hp,hm⟩ := hmem x hx
    have ep := (hf _ hp).comp x ((hasDerivAt_id' x).const_add t)
    have em := (hf _ hm).comp x ((hasDerivAt_id' x).const_sub t)
    apply HasDerivAt.hasDerivWithinAt
    convert ep.sub em using 1
    simp [Function.comp_def]
  · intro x hx
    obtain ⟨hp,hm⟩ := hmem x hx
    have ep := (hg _ hp).comp x ((hasDerivAt_id' x).const_add t)
    have em := (hg _ hm).comp x ((hasDerivAt_id' x).const_sub t)
    apply HasDerivAt.hasDerivWithinAt
    convert ep.add em using 1
    simp [Function.comp_def, sub_eq_add_neg]
  · intro x hx
    rw [interior_Icc] at hx
    exact sub_nonneg.mpr (hh _ hx)

theorem radial_convex (f g : ℝ → ℝ) (t L : ℝ) (hL : 0 ≤ L) (cf : Continuous f)
    (hf : ∀ y ∈ Ioo (t-L) (t+L), HasDerivAt f (g y) y)
    (hd : ConvexOn ℝ (Icc 0 L) (fun x ↦ g (t+x)-g (t-x))) :
    ConvexOn ℝ (Icc 0 (L^2)) (radial f t) := by
  have hmem : ∀ x ∈ interior (Icc 0 (L^2)), 0 < Real.sqrt x ∧ Real.sqrt x < L := by
    rw [interior_Icc]
    rintro x ⟨hx,hz⟩
    exact ⟨Real.sqrt_pos.2 hx, (Real.sqrt_lt hx.le hL).2 hz⟩
  have hder : ∀ x ∈ interior (Icc 0 (L^2)), HasDerivAt (radial f t)
      (((g (t+Real.sqrt x)-g (t-Real.sqrt x))/Real.sqrt x)/4) x := by
    intro x hx
    obtain ⟨hp,hm⟩ := hmem x hx
    rw [interior_Icc] at hx
    have hs := Real.hasDerivAt_sqrt hx.1.ne'
    have ep := (hf (t+Real.sqrt x) ⟨by linarith,by linarith⟩).comp x (hs.const_add t)
    have em := (hf (t-Real.sqrt x) ⟨by linarith,by linarith⟩).comp x (hs.const_sub t)
    unfold radial
    convert (ep.add em).div_const 2 using 1
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact (((cf.comp (continuous_const.add Real.continuous_sqrt)).add
      (cf.comp (continuous_const.sub Real.continuous_sqrt))).div_const 2).continuousOn
  · exact fun x hx ↦ (hder _ hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(hder _ hx).deriv, (hder _ hy).deriv]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 4)
    obtain ⟨ax,bx⟩ := hmem x hx
    obtain ⟨ay,by'⟩ := hmem y hy
    have h := hd.secant_mono (a := 0) (x := Real.sqrt x) (y := Real.sqrt y)
      ⟨le_rfl,hL⟩ ⟨ax.le,bx.le⟩ ⟨ay.le,by'.le⟩ ax.ne' ay.ne' (Real.sqrt_le_sqrt hxy)
    simpa only [add_zero,sub_zero,sub_self] using h

#print axioms radial_convex
end
end C06Local
