import Radial

namespace C06Local
open Set
noncomputable section

theorem radial_low {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 2) :
    ConvexOn ℝ (Icc 0 1) (radial (fun x ↦ x ^ r) 1) := by
  let g := fun x : ℝ ↦ r*x^(r-1)
  let h := fun x : ℝ ↦ (r*(r-1))*x^(r-2)
  let j := fun x : ℝ ↦ (r*(r-1)*(r-2))*x^(r-3)
  have cd : ConvexOn ℝ (Icc 0 1) (fun x ↦ g (1+x)-g (1-x)) := by
    apply diff_convex g h j
    · exact continuous_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ r-1))
    · rintro y ⟨h0,_⟩
      have hy : y ≠ 0 := by linarith
      unfold g h
      convert (Real.hasDerivAt_rpow_const (x := y) (p := r-1) (Or.inl hy)).const_mul r using 1
      ring_nf
    · rintro y ⟨h0,_⟩
      have hy : y ≠ 0 := by linarith
      unfold h j
      convert (Real.hasDerivAt_rpow_const (x := y) (p := r-2) (Or.inl hy)).const_mul (r*(r-1)) using 1
      ring_nf
    · rintro x ⟨hx,hu'⟩
      have hn : r*(r-1)*(r-2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
      exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos
        (show 0 < 1-x by linarith) (show 1-x ≤ 1+x by linarith) (show r-3 ≤ 0 by linarith)) hn
  have h0 := radial_convex (fun x ↦ x ^ r) g 1 1 zero_le_one
    (Real.continuous_rpow_const (by linarith)) (fun _ _ ↦ Real.hasDerivAt_rpow_const (Or.inr hr)) cd
  simpa only [one_pow] using h0

theorem chord_low {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 2) (s : ℝ)
    (hp : 0 ≤ 1+s) (hm : 0 ≤ 1-s) :
    ((1+s)^r + (1-s)^r)/2 ≤ 1+((2:ℝ)^(r-1)-1)*s^2 := by
  have hc := radial_low hr hu
  have hs : 0 ≤ 1-s^2 := by nlinarith [mul_nonneg hp hm]
  have j := hc.2 (x := 0) ⟨le_rfl, zero_le_one⟩ (y := 1) ⟨zero_le_one, le_rfl⟩
    hs (sq_nonneg s) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add,
      radial_sq] at j
  have h0 : radial (fun x ↦ x^r) 1 0 = 1 := by simp [radial]
  have h1 : radial (fun x ↦ x^r) 1 1 = (2:ℝ)^(r-1) := by
    simp only [radial]
    rw [Real.sqrt_one, one_add_one_eq_two, sub_self, Real.zero_rpow (by linarith : r ≠ 0),
        add_zero, Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  rw [h0,h1] at j
  linarith only [j]

theorem homogeneous {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 2) (a b : ℝ) :
    two (fun x ↦ x^r) a b ≤ (2:ℝ)^(r-1)*(a^2+b^2)^r -
      ((2:ℝ)^(r-1)-1) * ((a^2-b^2)^2/(a^2+b^2)^(2-r)) := by
  let u := a^2+b^2
  have un : 0 ≤ u := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases un.eq_or_lt with he|up
  · have ha : a=0 := by unfold u at he; nlinarith [sq_nonneg b]
    have hb : b=0 := by unfold u at he; nlinarith [sq_nonneg a]
    simp [two, ha, hb, Real.zero_rpow (by linarith : r ≠ 0)]
  let s := 2*a*b/u
  have eu : u ≠ 0 := up.ne'
  have ep : u*(1+s) = (a+b)^2 := by
    unfold s
    field_simp
    unfold u
    ring
  have em : u*(1-s) = (a-b)^2 := by
    unfold s
    field_simp
    unfold u
    ring
  have hp : 0 ≤ 1+s := nonneg_of_mul_nonneg_right (ep.symm ▸ sq_nonneg _) up
  have hm : 0 ≤ 1-s := nonneg_of_mul_nonneg_right (em.symm ▸ sq_nonneg _) up
  have j := mul_le_mul_of_nonneg_left (chord_low hr hu s hp hm) (Real.rpow_nonneg up.le r)
  have e2 : ((a+b)^2)^r = u^r*(1+s)^r := by rw [←ep, Real.mul_rpow up.le hp]
  have e3 : ((a-b)^2)^r = u^r*(1-s)^r := by rw [←em, Real.mul_rpow up.le hm]
  have e4 : (a^2-b^2)^2/u^(2-r) = u^r*(1-s^2) := by
    rw [Real.rpow_sub up, Real.rpow_two]
    have rp : u^r ≠ 0 := (Real.rpow_pos_of_pos up _).ne'
    unfold s
    field_simp
    unfold u
    ring
  change two (fun x ↦ x^r) a b ≤ (2:ℝ)^(r-1)*u^r - ((2:ℝ)^(r-1)-1)*((a^2-b^2)^2/u^(2-r))
  simp only [two]
  rw [e2,e3,e4]
  linarith only [j]

theorem power_chords {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 2) :
    Chords (fun x ↦ x^r) (fun x ↦ x^(2-r)) ((2:ℝ)^(r-1)) := by
  refine ⟨Real.one_le_rpow (by norm_num) (by linarith),
    fun _ hx ↦ Real.rpow_pos_of_pos hx _, Real.rpow_nonneg le_rfl _,
    ?_, chord_low hr hu, homogeneous hr hu⟩
  intro s hp hm
  have hc := Real.concaveOn_rpow (p := 2-r) (by linarith) (by linarith)
  have k := hc.2 (x := 1+s) hp (y := 1-s) hm 
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at k
  rw [show (1/2:ℝ)*(1+s)+1/2*(1-s)=1 by ring, Real.one_rpow] at k
  linarith only [k]

theorem four_low {r x y z w : ℝ} (hr : 1 ≤ r) (hu : r ≤ 2) (hn : x^2+y^2+z^2+w^2=1) :
    eight (fun v ↦ v^r) x y z w ≤ (1+((2:ℝ)^(r-1))^2)/2 :=
  (power_chords hr hu).four x y z w hn

#print axioms chord_low
#print axioms power_chords
#print axioms four_low

end
end C06Local
