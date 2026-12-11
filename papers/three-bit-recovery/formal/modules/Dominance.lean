import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
open Matrix
open scoped ComplexOrder BigOperators
namespace Recovery.Data
theorem dominantPSD {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (ha : A.IsHermitian)
    (hd : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ A i i) : A.PosSemidef := by
  apply ha.posSemidef_of_eigenvalues_nonneg
  intro i
  have hm := ha.eigenvalues_mem_spectrum_real i
  rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv (Pi.basisFun ℝ n))] at hm
  have he : Module.End.HasEigenvalue (Matrix.toLin' A) (ha.eigenvalues i) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hm
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall,Real.dist_eq] at hj
  simp only [Real.norm_eq_abs] at hj
  have h := neg_abs_le (ha.eigenvalues i - A j j)
  linarith [hd j]
end Recovery.Data
