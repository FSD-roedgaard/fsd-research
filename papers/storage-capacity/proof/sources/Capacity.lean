import Tensor
import LocalMoment

namespace Capacity
open Finset
noncomputable section

theorem transform (m : ℕ) (r : ℝ) (hr : 1 ≤ r) : TransformBound m r :=
  tensor m r hr (fun x y z w => C06Local.block r x y z w hr)

/-- Physical finite bank bound, using the parameter r = p/2. -/
theorem physical_moment {m b : ℕ} (C : Word (2*m) → Word b)
    (k : Word m → ℕ) (g : Word m → Word (2*m) × Word b → Bool)
    (run : ∀ c, Program (affine (joint (2*m) b)) (k c) (g c))
    {r : ℝ} (hr : 1 ≤ r) :
    (∑ c, ((4:ℝ)^(1-r))^(k c) * ((bias m b C c (g c))^2)^r) ≤
      (2:ℝ)^b * (1+(4:ℝ)^(1-r))^m :=
  bank_of_transform C k g run hr (transform m r hr)

/-- Exact cost profile, in the original variable z. -/
theorem exact_bank {m b : ℕ} (C : Word (2*m) → Word b)
    (k : Word m → ℕ) (g : Word m → Word (2*m) × Word b → Bool)
    (run : ∀ c, Program (affine (joint (2*m) b)) (k c) (g c))
    (correct : ∀ c x, phase m c x * sign (g c (x,C x)) = 1)
    {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    (∑ c, z^(k c)) ≤ (2:ℝ)^b * (1+z)^m := by
  have one (c : Word m) : bias m b C c (g c) = 1 := by
    have nz : (Fintype.card (Word (2*m)):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [bias,avg,correct,nz]
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  let r := 1 - Real.log z / Real.log 4
  have hr : 1 ≤ r := (le_sub_self_iff 1).mpr
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz.le hu) h4.le)
  have he : (4:ℝ)^(1-r) = z := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4)]
    unfold r
    rw [sub_sub_cancel, mul_div_cancel₀ _ h4.ne', Real.exp_log hz]
  simpa only [he,one,one_pow,Real.one_rpow,mul_one] using physical_moment C k g run hr

#print axioms transform
#print axioms physical_moment
#print axioms exact_bank
end
end Capacity
