import Binary
import Mathlib.Analysis.MeanInequalities

namespace Capacity
open Finset
open scoped Classical
noncomputable section

variable {Z I : Type} [Fintype Z] [Fintype I] [Nonempty Z]

theorem sparse_pairing {H : I → Z → ℝ} (B : Basis H) (cl : Closed (affine H))
    {k : ℕ} {g : Z → Bool} (P : Program (affine H) k g)
    {r : ℝ} (hr : 1 ≤ r) (v : I → ℝ) :
    ((4:ℝ)^(1-r))^k * (((∑ i, hat H g i * v i)^2)^r) ≤ ∑ i, ((v i)^2)^r := by
  let s := support H g
  have eqn : (∑ i, hat H g i * v i) = ∑ i ∈ s, hat H g i * v i := by
    apply (sum_subset (subset_univ s) ?_).symm
    intro i _ hi
    simp only [s,support,mem_filter,mem_univ,true_and,not_not,ne_eq] at hi
    simp [hi]
  have h1 : (∑ i ∈ s, (hat H g i)^2) ≤ 1 := by
    rw [←parseval B g]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq s (hat H g) v
  have h2 : (∑ i, hat H g i * v i)^2 ≤ ∑ i ∈ s, (v i)^2 := by
    rw [eqn]
    exact cs.trans (mul_le_of_le_one_left (sum_nonneg fun i _ => sq_nonneg _) h1)
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (f := fun i => (v i)^2) hr
    (fun i _ => sq_nonneg _)
  have le : (s.card:ℝ) ≤ (4:ℝ)^k := by exact_mod_cast (sparse B cl P)
  have op : ((4:ℝ)^(1-r))^k * ((4:ℝ)^k)^(r-1) = 1 := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4), ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4),
      ←Real.rpow_add (by norm_num : (0:ℝ)<4)]
    rw [show (1-r)*(k:ℝ)+(k:ℝ)*(r-1)=0 by ring, Real.rpow_zero]
  have big : ((∑ i, hat H g i * v i)^2)^r ≤ ((4:ℝ)^k)^(r-1) * ∑ i, ((v i)^2)^r := by
    refine (Real.rpow_le_rpow (sq_nonneg _) h2 (by linarith)).trans (h3.trans ?_)
    apply mul_le_mul (Real.rpow_le_rpow (by positivity) le (by linarith))
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => Real.rpow_nonneg (sq_nonneg _) _))
      (sum_nonneg fun i _ => Real.rpow_nonneg (sq_nonneg _) _) (by positivity)
  refine (mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ ((4:ℝ)^(1-r))^k)).trans ?_
  rw [←mul_assoc,op,one_mul]

def TransformBound (m : ℕ) (r : ℝ) :=
  ∀ f : Word (2*m) → ℝ,
    (∑ c, ∑ a, ((T m f c a)^2)^r) ≤
    (1+(4:ℝ)^(1-r))^m * (avg fun x => (f x)^2)^r

theorem bank_of_transform {m b : ℕ} (C : Word (2*m) → Word b)
    (k : Word m → ℕ) (g : Word m → Word (2*m) × Word b → Bool)
    (run : ∀ c, Program (affine (joint (2*m) b)) (k c) (g c))
    {r : ℝ} (hr : 1 ≤ r) (op : TransformBound m r) :
    (∑ c, ((4:ℝ)^(1-r))^(k c) * ((bias m b C c (g c))^2)^r) ≤
      (2:ℝ)^b * (1+(4:ℝ)^(1-r))^m := by
  let f (u : Word b) : Word (2*m) → ℝ := fun x => chi b u (C x)
  have h (c : Word m) :
      ((4:ℝ)^(1-r))^(k c) * ((bias m b C c (g c))^2)^r ≤
        ∑ u, ∑ a, ((T m (f u) c a)^2)^r := by
    rw [graph_identity, sum_comm, ← Fintype.sum_prod_type']
    exact sparse_pairing (joint_basis _ _) (joint_closed _ _) (run c) hr
      (fun i => T m (f i.2) c i.1)
  have B (u : Word b) : (∑ c, ∑ a, ((T m (f u) c a)^2)^r) ≤ (1+(4:ℝ)^(1-r))^m := by
    have eqn : avg (fun x => (f u x)^2) = 1 := by
      have nz : (Fintype.card (Word (2*m)) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero (α := Word (2*m)))
      simp [avg,f,chi_sq,nz]
    simpa only [eqn,Real.one_rpow,mul_one] using op (f u)
  refine (sum_le_sum (s:=univ) (fun c _ => h c)).trans ?_
  rw [sum_comm]
  simpa [cardWord] using sum_le_sum (s:=univ) (fun u _ => B u)

#print axioms sparse_pairing
#print axioms bank_of_transform
end
end Capacity
