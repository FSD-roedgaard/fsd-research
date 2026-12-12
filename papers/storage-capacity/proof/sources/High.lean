import Low

namespace C06Local
open Set
noncomputable section

theorem increasing_odd {a b e : ℝ} (he : 0 ≤ e) (hab : a ≤ b) :
    a*(a^2)^e ≤ b*(b^2)^e := by
  rcases le_total 0 a with ha|ha
  · exact mul_le_mul hab (Real.rpow_le_rpow (sq_nonneg a) (by nlinarith) he)
      (Real.rpow_nonneg (sq_nonneg a) _) (ha.trans hab)
  rcases le_total 0 b with hb|hb
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (Real.rpow_nonneg (sq_nonneg _) _)).trans
      (mul_nonneg hb (Real.rpow_nonneg (sq_nonneg _) _))
  calc
    _ ≤ a*(b^2)^e := mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow (sq_nonneg b) (by nlinarith) he) ha
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (sq_nonneg _) _)

theorem radial_high {r : ℝ} (hr : 2 ≤ r) (t L : ℝ) (hL : 0 ≤ L) :
    ConvexOn ℝ (Icc 0 (L^2)) (radial (fun x ↦ (x^2)^r) t) := by
  let g := fun x : ℝ ↦ (2*r)*(x*(x^2)^(r-1))
  let h := fun x : ℝ ↦ (2*r*(2*r-1))*(x^2)^(r-1)
  let j := fun x : ℝ ↦ (4*r*(2*r-1)*(r-1))*(x*(x^2)^(r-2))
  have hc : Continuous (fun x : ℝ ↦ (x^2)^(r-1)) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ r-1)).comp (continuous_id.pow 2)
  have hs (x : ℝ) : HasDerivAt (fun v : ℝ ↦ v^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have hd (x : ℝ) : HasDerivAt (fun v : ℝ ↦ (v^2)^(r-1))
      (2*x*(r-1)*(x^2)^(r-2)) x := by
    convert (hs x).rpow_const (p := r-1) (Or.inr (by linarith)) using 1
    ring_nf
  have cd : ConvexOn ℝ (Icc 0 L) (fun x ↦ g (t+x)-g (t-x)) := by
    apply diff_convex g h j
    · exact continuous_const.mul (continuous_id.mul hc)
    · intro y _
      have e : (y^2)^(r-1) = (y^2)^(r-2)*y^2 := by
        rw [show r-1 = r-2+1 by ring]
        exact Real.rpow_add_one' (sq_nonneg y) (by linarith)
      unfold g h
      convert ((hasDerivAt_id' y).mul (hd y)).const_mul (2*r) using 1
      rw [e]
      ring
    · intro y _
      unfold h j
      convert (hd y).const_mul (2*r*(2*r-1)) using 1
      ring
    · rintro x ⟨hx,_⟩
      have hn : 0 ≤ 4*r*(2*r-1)*(r-1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
      exact mul_le_mul_of_nonneg_left (increasing_odd (by linarith : 0 ≤ r-2)
        (show t-x ≤ t+x by linarith)) hn
  apply radial_convex (fun x ↦ (x^2)^r) g t L hL _ _ cd
  · exact (Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp (continuous_id.pow 2)
  · intro y _
    unfold g
    convert (hs y).rpow_const (p := r) (Or.inr (by linarith)) using 1
    ring

theorem balance_endpoints {F : ℝ → ℝ} {u v w : ℝ} (hc : ConvexOn ℝ (Icc 0 w) F)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=w) : F u + F v ≤ F 0 + F w := by
  rcases hu.eq_or_lt with h|h
  · rw [←h, zero_add] at he
    rw [←h, he]
  rcases hv.eq_or_lt with g|g
  · rw [←g, add_zero] at he
    rw [←g, he, add_comm]
  have hw : 0 < w := by linarith
  have a := hc.secant_mono_aux1 (x := 0) (y := u) (z := w) ⟨le_rfl,hw.le⟩
    ⟨hw.le,le_rfl⟩ h (by linarith)
  have b := hc.secant_mono_aux1 (x := 0) (y := v) (z := w) ⟨le_rfl,hw.le⟩
    ⟨hw.le,le_rfl⟩ g (by linarith)
  apply le_of_mul_le_mul_left _ hw
  linarith only [a,b,congrArg (fun s ↦ s*F 0) he,congrArg (fun s ↦ s*F w) he]

theorem power_smooth {r : ℝ} (hr : 2 ≤ r) : Smooth (fun x ↦ x^r) := by
  intro t a b c hc
  have hv := radial_high hr t |c+c| (abs_nonneg _)
  rw [sq_abs] at hv
  have he := balance_endpoints hv (sq_nonneg (a+b)) (sq_nonneg (a-b)) (by linarith only [hc])
  rw [radial_sq, radial_sq, radial_sq] at he
  have h0 : radial (fun x ↦ (x^2)^r) t 0 = two (fun x ↦ x^r) t (c-c) := by
    simp only [radial, two, Real.sqrt_zero, sub_self]
  rw [h0] at he
  unfold fourTerms two
  unfold two at he
  linarith only [he]

theorem four_high {r x y z w : ℝ} (hr : 2 ≤ r) (hn : x^2+y^2+z^2+w^2=1) :
    eight (fun v ↦ v^r) x y z w ≤ (1+((2:ℝ)^(r-1))^2)/2 := by
  let a := Real.sqrt ((x^2+y^2)/2)
  let b := Real.sqrt ((z^2+w^2)/2)
  have ha : x^2+y^2 = 2*a^2 := by
    unfold a
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg x,sq_nonneg y] : 0 ≤ (x^2+y^2)/2)]
    ring
  have hb : z^2+w^2 = 2*b^2 := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg z,sq_nonneg w] : 0 ≤ (z^2+w^2)/2)]
    ring
  apply le_trans ((power_smooth hr).four x y z w a b ha hb hn)
  rw [Real.one_rpow,Real.zero_rpow (by linarith : r ≠ 0), Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  rw [show (4:ℝ)^r = (2^r)^2 by rw [show (4:ℝ) = 2*2 by norm_num,
    Real.mul_rpow (by norm_num) (by norm_num), sq]]
  exact le_of_eq (by ring)

/-- Sharp four-coordinate bound at every real exponent p = 2r ≥ 2. -/
theorem four_all {r x y z w : ℝ} (hr : 1 ≤ r) (hn : x^2+y^2+z^2+w^2=1) :
    eight (fun v ↦ v^r) x y z w ≤ (1+((2:ℝ)^(r-1))^2)/2 := by
  rcases le_total r 2 with hu|hu
  · exact four_low hr hu hn
  · exact four_high hu hn

#print axioms power_smooth
#print axioms four_high
#print axioms four_all
end
end C06Local
