import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The comparison polynomial is an input from the matrix proof.
   For u² = (N−k)/(N−2), c² = (N−k+1)/N is the preceding simplex root.
   No operator, optimization, or spectral assertion is formalized here. -/
namespace ListComparison

theorem adjacent {N u c z : ℝ} (hN : 3 ≤ N) (hu : 0 < u) (hu1 : u < 1)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hroot : N*c^2 = (N-2)*u^2+1)
    (hpoly : (N-1)*(z+1-u)^2 + z^2 ≤ N-1) : z < c := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N-1 := by linarith
  have ht : 0 < 1-u := by linarith
  have hsq : 0 < (N*c)^2 - ((N-1)*u)^2 := by
    have heq : (N*c)^2 - ((N-1)*u)^2 = N-u^2 := by
      calc
        _ = N*(N*c^2) - ((N-1)*u)^2 := by ring
        _ = N-u^2 := by rw [hroot]; ring
    rw [heq]
    linarith only [hN, mul_pos ht (show 0 < 1+u by linarith)]
  have hcmp : 0 < N*c-(N-1)*u := by
    by_contra! h
    have hsum := add_nonneg (mul_nonneg hN0.le hc) (mul_pos hN1 hu).le
    linarith only [hsq, mul_nonpos_of_nonpos_of_nonneg h hsum]
  have hfactor : 0 < 1+u+2*(N-1)*(c-u) := by
    apply lt_of_mul_lt_mul_left _ hN0.le
    linarith only [mul_pos hN0 ht, hu, mul_pos hN1 hcmp]
  have hgap : N-1 < (N-1)*(c+1-u)^2+c^2 := by
    linarith only [hroot, mul_pos ht hfactor]
  by_contra! hcz
  have hcmp₁ : (c+1-u)^2 ≤ (z+1-u)^2 := by
    have h₁ : 0 ≤ c+1-u := by linarith
    simpa [pow_two] using
      (mul_self_le_mul_self h₁ (show c+1-u ≤ z+1-u by linarith))
  have hcmp₂ : c^2 ≤ z^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hcz) (add_nonneg hz hc)]
  linarith only [hgap, hpoly, hcmp₂, mul_le_mul_of_nonneg_left hcmp₁ hN1.le]

#print axioms adjacent
end ListComparison
