import Binary
import Mathlib.Analysis.MeanInequalities

namespace Capacity
open Finset
noncomputable section

/-- Minkowski with a common unrooted constant, valid also for zero norms. -/
private theorem mix_add {I : Type} [Fintype I] {r D : ℝ}
    (hr : 1 ≤ r) (hD : 0 ≤ D)
    {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (fa : (∑ i, (f i)^r) ≤ D*a^r) (gb : (∑ i, (g i)^r) ≤ D*b^r) :
    (∑ i, (f i + g i)^r) ≤ D*(a+b)^r := by
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ip : 0 < r⁻¹ := inv_pos.mpr rp
  have lhs : 0 ≤ ∑ i, (f i + g i)^r :=
    sum_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) _
  have rhs := mul_nonneg hD (Real.rpow_nonneg (add_nonneg ha hb) r)
  apply (Real.rpow_le_rpow_iff lhs rhs ip).mp
  have mink := Real.Lp_add_le_of_nonneg univ hr (fun i _ => hf i) (fun i _ => hg i)
  rw [one_div] at mink
  refine mink.trans ?_
  have fpos : 0 ≤ ∑ i, (f i)^r := sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  have gpos : 0 ≤ ∑ i, (g i)^r := sum_nonneg fun i _ => Real.rpow_nonneg (hg i) _
  refine (add_le_add (Real.rpow_le_rpow fpos fa ip.le)
    (Real.rpow_le_rpow gpos gb ip.le)).trans ?_
  rw [Real.mul_rpow hD (Real.rpow_nonneg ha r), Real.rpow_rpow_inv ha rp.ne',
      Real.mul_rpow hD (Real.rpow_nonneg hb r), Real.rpow_rpow_inv hb rp.ne',
      Real.mul_rpow hD (Real.rpow_nonneg (add_nonneg ha hb) r),
      Real.rpow_rpow_inv (add_nonneg ha hb) rp.ne', mul_add]

/-- The four-fiber step in tensorizing a single raw-pair estimate. -/
theorem four_mix {I : Type} [Fintype I] {r D : ℝ}
    (hr : 1 ≤ r) (hD : 0 ≤ D) (f g h j : I → ℝ) (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (fa : (∑ i, ((f i)^2)^r) ≤ D*a^r)
    (gb : (∑ i, ((g i)^2)^r) ≤ D*b^r)
    (hc' : (∑ i, ((h i)^2)^r) ≤ D*c^r)
    (jd : (∑ i, ((j i)^2)^r) ≤ D*d^r) :
    (∑ i, (((f i)^2+(g i)^2+(h i)^2+(j i)^2)/4)^r) ≤ D*((a+b+c+d)/4)^r := by
  have p1 (i : I) := sq_nonneg (f i)
  have p2 (i : I) := sq_nonneg (g i)
  have p3 (i : I) := sq_nonneg (h i)
  have p4 (i : I) := sq_nonneg (j i)
  have p12 (i : I) := add_nonneg (p1 i) (p2 i)
  have p123 (i : I) := add_nonneg (p12 i) (p3 i)
  have p1234 (i : I) := add_nonneg (p123 i) (p4 i)
  have h12 := mix_add hr hD p1 p2 ha hb fa gb
  have h123 := mix_add hr hD p12 p3 (add_nonneg ha hb) hc h12 hc'
  have h1234 := mix_add hr hD p123 p4 (add_nonneg (add_nonneg ha hb) hc) hd h123 jd
  have q : (0 : ℝ) ≤ 4 := by norm_num
  have abcd := add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd
  simp only [fun i => Real.div_rpow (p1234 i) q r, ← sum_div,
    Real.div_rpow abcd q r, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1234 (Real.rpow_nonneg q _)

#print axioms four_mix
end
end Capacity
