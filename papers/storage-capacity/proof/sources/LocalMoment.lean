import High

namespace C06Local
noncomputable section

theorem scale_eight (r t x y z w : ℝ) :
    eight (fun v ↦ v^r) (t*x) (t*y) (t*z) (t*w) =
      (t^2)^r * eight (fun v ↦ v^r) x y z w := by
  have hp (a : ℝ) : ((t*a)^2)^r = (t^2)^r * (a^2)^r := by
    rw [mul_pow,Real.mul_rpow (sq_nonneg t) (sq_nonneg a)]
  simp only [eight, ← mul_add, ← mul_sub, hp]
  ring

/-- Homogeneous version. The eight terms are half of the sixteen Rademacher
    choices modulo simultaneous negation. No assumption about nonzero norm. -/
theorem homogeneous_four (r x y z w : ℝ) (hr : 1 ≤ r) :
    eight (fun v ↦ v^r) x y z w ≤
      ((1+((2:ℝ)^(r-1))^2)/2)*(x^2+y^2+z^2+w^2)^r := by
  let u := x^2+y^2+z^2+w^2
  have hn : 0 ≤ u := by
    unfold u
    nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
  rcases hn.eq_or_lt with h0|hu
  · unfold u at h0
    have hx : x=0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]
    have hy : y=0 := by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg w]
    have hz : z=0 := by nlinarith [sq_nonneg y,sq_nonneg x,sq_nonneg w]
    have hw : w=0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg x]
    simp [eight,hx,hy,hz,hw, Real.zero_rpow (by linarith : r ≠ 0)]
  let s := Real.sqrt u
  have ss : s^2=u := Real.sq_sqrt hu.le
  have sn : s ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have e : (x/s)^2+(y/s)^2+(z/s)^2+(w/s)^2=1 := by
    rw [div_pow,div_pow,div_pow,div_pow,←add_div,←add_div,←add_div,ss]
    exact div_self hu.ne'
  have k := mul_le_mul_of_nonneg_left (four_all hr e) (Real.rpow_nonneg (sq_nonneg s) r)
  rw [←scale_eight, mul_div_cancel₀ _ sn, mul_div_cancel₀ _ sn, mul_div_cancel₀ _ sn,
      mul_div_cancel₀ _ sn, ss, mul_comm] at k
  exact k

#print axioms homogeneous_four

/-- The eight normalized Walsh coefficients of one product block, written in
    sign order. Coefficient zero of a raw input pair fixes its first sign. -/
def blockSum (r x y z w : ℝ) : ℝ :=
  (((x+y+z+w)/4)^2)^r + (((x+y+z-w)/4)^2)^r +
  (((x+y-z+w)/4)^2)^r + (((x+y-z-w)/4)^2)^r +
  (((x-y+z+w)/4)^2)^r + (((x-y+z-w)/4)^2)^r +
  (((x-y-z+w)/4)^2)^r + (((x-y-z-w)/4)^2)^r

theorem block (r x y z w : ℝ) (hr : 1 ≤ r) :
    blockSum r x y z w ≤ (1+(4:ℝ)^(1-r))*((x^2+y^2+z^2+w^2)/4)^r := by
  have h := mul_le_mul_of_nonneg_left (homogeneous_four r (x/4) (y/4) (z/4) (w/4) hr)
    (by norm_num : (0:ℝ) ≤ 8)
  have e : blockSum r x y z w = 8 * eight (fun v ↦ v^r) (x/4) (y/4) (z/4) (w/4) := by
    unfold blockSum eight
    ring_nf
  rw [e]
  apply le_trans h
  let s := (x^2+y^2+z^2+w^2)/4
  have hs : 0 ≤ s := by
    unfold s
    nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
  have hn : (x/4)^2+(y/4)^2+(z/4)^2+(w/4)^2=s/4 := by unfold s; ring
  have h4 : (4:ℝ)^r = ((2:ℝ)^r)^2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
  have hp : (4:ℝ)^r ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [hn, Real.div_rpow hs (by norm_num), Real.rpow_sub (by norm_num : (0:ℝ)<4),
    Real.rpow_one,Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  change 8 * ((1 + (2 ^ r / 2) ^ 2) / 2 * (s ^ r / 4 ^ r)) ≤ (1 + 4 / 4 ^ r) * s ^ r
  apply le_of_eq
  field_simp
  rw [h4]
  ring

#print axioms block
end
end C06Local
