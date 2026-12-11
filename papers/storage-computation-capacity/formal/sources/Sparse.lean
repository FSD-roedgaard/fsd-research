import Rate

namespace C04Sparse
open Real Filter
open scoped Topology

/-- Binary entropy measured in nats. No extension outside the probability interval is used. -/
noncomputable def entropy (s : ℝ) := -s*log s - (1-s)*log (1-s)

/-- The finite entropy-remainder estimate has absolute constants and needs no Stirling expansion. -/
theorem remainder (s : ℝ) (hs : 0<s) (hlt : s<1) :
    1-s ≤ entropy s/s+log s ∧ entropy s/s+log s≤1 := by
  have tpos : 0<1-s := sub_pos.mpr hlt
  have upper := Real.log_le_sub_one_of_pos tpos
  have lower := Real.one_sub_inv_le_log_of_pos tpos
  have li := mul_le_mul_of_nonneg_left lower tpos.le
  have ui := mul_le_mul_of_nonneg_left upper tpos.le
  have number : (1-s)*(1-(1-s)⁻¹) = -s := by field_simp [tpos.ne'];ring
  rw [number] at li
  dsimp [entropy]
  constructor
  · rw [←sub_le_iff_le_add,le_div_iff₀ hs];nlinarith
  · rw [←le_sub_iff_add_le,div_le_iff₀ hs];nlinarith

/-- The sparse second-order coefficient follows from o(k) error compared with
    the binomial entropy scale, for arbitrary sequences of lengths and budgets. -/
theorem second_term {m k b : ℕ → ℕ} (ha : ∀ᶠ i in atTop, 0 < k i ∧ k i < m i)
    (small : Tendsto (fun i => (k i:ℝ)/m i) atTop (𝓝 0))
    (envelope : Tendsto
      (fun i => (((m i:ℝ)-b i)*log 2 - (m i:ℝ)*entropy ((k i:ℝ)/m i))/k i)
      atTop (𝓝 0)) :
    Tendsto (fun i => (((m i:ℝ)-b i)-(k i:ℝ)*(log ((m i:ℝ)/k i)/log 2))/k i)
      atTop (𝓝 (1/log 2)) := by
  let a := fun i => (k i : ℝ)/m i
  have little : Tendsto a atTop (𝓝 0) := small
  have wl : Tendsto (fun i => 1-a i) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub little
  have bounds : ∀ᶠ i in atTop, 1-a i ≤ entropy (a i)/a i + log (a i) ∧
      entropy (a i)/a i+log (a i)≤1 := by
    filter_upwards [ha] with i hi
    have pk : 0<(k i:ℝ) := by exact_mod_cast hi.1
    have pm : 0<(m i:ℝ) := by exact_mod_cast hi.1.trans hi.2
    exact remainder _ (div_pos pk pm) ((div_lt_one pm).mpr (by exact_mod_cast hi.2))
  have scaled : Tendsto (fun i => entropy (a i)/a i+log (a i)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' wl tendsto_const_nhds
      (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))
  have joint := (envelope.add scaled).div_const (log 2)
  simp only [zero_add] at joint
  apply joint.congr'
  filter_upwards [ha] with i hi
  have pk : 0<(k i:ℝ) := by exact_mod_cast hi.1
  have pm : 0<(m i:ℝ) := by exact_mod_cast hi.1.trans hi.2
  dsimp [a]
  rw [log_div pm.ne' pk.ne',log_div pk.ne' pm.ne']
  field_simp [pm.ne',pk.ne', (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']; ring

#print axioms remainder
#print axioms second_term
end C04Sparse
