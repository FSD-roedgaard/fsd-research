import Parameters

namespace C04Assembly
open Real Filter C04Params C04Volume C04SparseConverse
open scoped Topology

private def Good (m k n t : ℕ) := k<n ∧ n+1≤(k+1)^8 ∧ min m (k*k)≤n ∧
      m*(k+1) ≤ n*2^t*(k+1)+m ∧ n*2^t≤m ∧
      ((n=m ∧ t=0) ∨ (0<t ∧ n+k≤2^t ∧ (n+k)*2^t≤m))

/-- Both finite constructions have the same quantitative conclusion. -/
def FiniteSupply := ∀ m k n t : ℕ, 2≤k → k<n →
    ((n=m ∧ t=0) ∨ (0<t ∧ n+k≤2^t ∧ (n+k)*2^t≤m)) →
    (k:ℝ)*t*log 2 + log (n.choose k:ℝ)-log ((n:ℝ)+1)-log 2 ≤
      ((m:ℝ)-C03Rate.optimum m k)*log 2

theorem complete (physical : FiniteSupply) (m k : ℕ → ℕ)
    (grow : Tendsto k atTop atTop) (sparse : Tendsto (fun i => (m i:ℝ)/k i) atTop atTop) :
    Tendsto (fun i => (((m i:ℝ)-C03Rate.optimum (m i) (k i))*log 2)/(k i)-log ((m i:ℝ)/k i)) atTop (𝓝 1) := by
  classical
  have choice (i : ℕ) : ∃ n t : ℕ, 2≤k i ∧ 2*k i≤m i → Good (m i) (k i) n t := by
    by_cases h : 2≤k i ∧ 2*k i≤m i
    · obtain ⟨n,t,prop⟩ := select _ _ h.1 h.2
      exact ⟨n,t,fun _ => prop⟩
    · exact ⟨0,0,fun v => False.elim (h v)⟩
  choose n t chosen using choice
  have hgood : ∀ᶠ i in atTop, 2≤k i ∧ Good (m i) (k i) (n i) (t i) := by
    filter_upwards [grow.eventually_ge_atTop 2,sparse.eventually_ge_atTop 2] with i kg sg
    have kp : (0:ℝ)<k i := by exact_mod_cast (show 0<k i by omega)
    have a := (le_div_iff₀ kp).mp sg
    exact ⟨kg, chosen i ⟨kg,by exact_mod_cast a⟩⟩
  have kgR : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have smaller : Tendsto (fun i => (n i:ℝ)/k i) atTop atTop := by
    apply tendsto_atTop.2
    intro v
    filter_upwards [hgood,sparse.eventually_ge_atTop v,kgR.eventually_ge_atTop v] with i hg sm kg
    have kp : (0:ℝ)<k i := by exact_mod_cast (show 0<k i by omega)
    rw [le_div_iff₀ kp] at sm ⊢
    have lo : min (m i:ℝ) ((k i:ℝ)*k i)≤n i := by exact_mod_cast hg.2.2.2.1
    exact (le_min sm (mul_le_mul_of_nonneg_right kg kp.le)).trans lo
  have inverse : Tendsto (fun i => (1:ℝ)/(k i)) atTop (𝓝 0) := by
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp kgR
  have inv1 : Tendsto (fun i => (1:ℝ)/((k i:ℝ)+1)) atTop (𝓝 0) := by
    have plus : Tendsto (fun i => (k i:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun i => by linarith) kgR
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp plus
  have logloss : Tendsto (fun i => log (1-1/((k i:ℝ)+1))) atTop (𝓝 0) := by
    have z : Tendsto (fun i => 1-1/((k i:ℝ)+1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub inv1
    simpa [Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp z
  have err : Tendsto (fun i => (8*(1+log (k i))+log 2)/(k i)) atTop (𝓝 0) := by
    have z := ((log_fraction.comp kgR).const_mul 8).add (inverse.const_mul (log 2))
    simpa [Function.comp_def,add_div,mul_div_assoc] using z
  have pos : ∀ᶠ i in atTop, 0<k i ∧ 0<m i := by
    filter_upwards [hgood,sparse.eventually_ge_atTop 2] with i hg hs
    have kp : (0:ℝ)<k i := by exact_mod_cast (show 0<k i by omega)
    have a := (le_div_iff₀ kp).mp hs
    exact ⟨by omega,by exact_mod_cast (show (0:ℝ)<m i by linarith)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he3 : 0<ε/4 := by positivity
  filter_upwards [hgood,pos,sparse_choose n k grow smaller he3,
    sparse_operational_converse m k pos sparse he3,
    logloss.eventually_const_le (by linarith : -(ε/4)<0),err.eventually_le_const he3] with i hg hp cv upper loss er
  obtain ⟨kn,poly,_,frac,_,arms⟩ := hg.2
  have kp : (0:ℝ)<k i := by exact_mod_cast hp.1
  have mp : (0:ℝ)<m i := by exact_mod_cast hp.2
  have np : (0:ℝ)<n i := by exact_mod_cast (hp.1.trans kn)
  have qp : 0<(2:ℝ)^(t i) := by positivity
  have supply := physical _ _ _ _ hg.1 kn arms
  have kp1 : 0<(k i:ℝ)+1 := by positivity
  have hp1 : 0<1-1/((k i:ℝ)+1) := by
    rw [sub_pos,div_lt_one kp1];linarith
  have fr : (m i:ℝ)*((k i:ℝ)+1)≤(n i:ℝ)*2^(t i)*((k i:ℝ)+1)+(m i:ℝ) := by exact_mod_cast frac
  have ratio : 1-1/((k i:ℝ)+1) ≤ (n i:ℝ)*2^(t i)/(m i) := by
    rw [show 1-1/((k i:ℝ)+1)=((k i:ℝ)+1-1)/((k i:ℝ)+1) by field_simp,
      div_le_div_iff₀ kp1 mp]
    nlinarith only [fr]
  have lg := log_le_log hp1 ratio
  rw [log_div (mul_pos np qp).ne' mp.ne',log_mul np.ne' qp.ne',log_pow] at lg
  have pp : (n i:ℝ)+1≤((k i:ℝ)+1)^8 := by exact_mod_cast poly
  have lpp := log_le_log (show 0<(n i:ℝ)+1 by positivity) pp
  rw [log_pow] at lpp
  norm_num at lpp
  have k1 : (1:ℝ)≤k i := by exact_mod_cast (show 1≤k i by omega)
  have lhk := log_le_log kp1 (show (k i:ℝ)+1≤2*(k i) by linarith)
  rw [log_mul (by norm_num) kp.ne'] at lhk
  have ltwo := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have pen := div_le_div_of_nonneg_right (show log ((n i:ℝ)+1)+log 2 ≤ 8*(1+log (k i))+log 2 by linarith) kp.le
  rw [add_div] at pen
  have pen' := pen.trans er
  have sp := div_le_div_of_nonneg_right supply kp.le
  have c : (k i:ℝ)*t i*log 2/k i = (t i:ℝ)*log 2 := by field_simp;ring
  simp only [sub_div,add_div,c] at sp
  rw [log_div np.ne' kp.ne'] at cv
  rw [log_div mp.ne' kp.ne'] at upper ⊢
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem complete_bits (physical : FiniteSupply) (m k : ℕ → ℕ)
    (grow : Tendsto k atTop atTop) (sparse : Tendsto (fun i => (m i:ℝ)/k i) atTop atTop) :
    Tendsto (fun i => ((m i:ℝ)-C03Rate.optimum (m i) (k i))/(k i)-
      (log ((m i:ℝ)/k i)/log 2)) atTop (𝓝 (1/log 2)) := by
  have z := (complete physical m k grow sparse).div_const (log 2)
  apply z.congr
  intro i
  have h : log (2:ℝ)≠0 := (log_pos (by norm_num)).ne'
  by_cases kz : k i=0
  · simp [kz]
  · have kn : (k i:ℝ)≠0 := by exact_mod_cast kz
    field_simp [h,kn]

#print axioms complete
#print axioms complete_bits
end C04Assembly
