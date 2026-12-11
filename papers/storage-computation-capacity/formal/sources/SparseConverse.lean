import Scalar
import Sparse

namespace C04SparseConverse
open C01 Real Filter C04Scalar C04Tensor
open scoped Topology

noncomputable def theta (r : ℝ) := r/(r+1)
noncomputable def expo (r : ℝ) := 1+1/r
noncomputable def tau (r : ℝ) := (1/2:ℝ)^r
noncomputable def eta (r : ℝ) := (3/5:ℝ)^r

theorem admissible : ∀ᶠ r : ℝ in atTop,
    10<r ∧ (99/100:ℝ)≤(1/16:ℝ)^(expo r-1) ∧ (2:ℝ)^(2-2*theta r)≤101/100 := by
  have invlim : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero (𝕜:=ℝ)
  have faclim : Tendsto (fun r : ℝ => 1/(r+1)) atTop (𝓝 0) :=
    invlim.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have el : Tendsto (fun r : ℝ => expo r-1) atTop (𝓝 0) := by simpa [expo] using invlim
  have tl : Tendsto (fun r : ℝ => 2-2*theta r) atTop (𝓝 0) := by
    have z := faclim.const_mul 2
    simp only [mul_zero] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    dsimp [theta];field_simp;ring
  have b : Tendsto (fun r : ℝ => (1/16:ℝ)^(expo r-1)) atTop (𝓝 1) := by
    simpa only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/16),Function.comp_def,mul_zero,Real.exp_zero] using (Real.continuous_exp.tendsto _).comp (el.const_mul (Real.log (1/16)))
  have c : Tendsto (fun r : ℝ => (2:ℝ)^(2-2*theta r)) atTop (𝓝 1) := by
    simpa [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] using (Real.continuous_exp.tendsto _).comp (tl.const_mul (Real.log 2))
  exact (eventually_gt_atTop (10:ℝ)).and ((b.eventually_const_le (by norm_num)).and
    (c.eventually_le_const (by norm_num)))

theorem operational {m k : ℕ} {r : ℝ} (hr : 10<r)
    (big : (99/100:ℝ)≤(1/16:ℝ)^(expo r-1)) (two : (2:ℝ)^(2-2*theta r)≤101/100)
    (C : List (Wire (Cube (pairN m)))) (works : ∀ u, Can (withCache (Aff _) C) k (pairQ m u)) :
    ((m:ℝ)-C.length)*log 2 ≤ k*(r+1)*log 2+
      (m:ℝ)*(tau r+(r+1)*(eta r)^2)/2 := by
  have rp : 0<r := by linarith
  have r1 : 0<r+1 := by linarith
  have p1 : 1<expo r := lt_add_of_pos_right _ (div_pos zero_lt_one rp)
  have p2 : expo r≤11/10 := by dsimp [expo];rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ rp];linarith
  have inv : theta r * expo r = 1 := by dsimp [theta,expo];field_simp
  have tp : 0<tau r := rpow_pos_of_pos (by norm_num) _
  have ep : 0<eta r := rpow_pos_of_pos (by norm_num) _
  have tcal : (tau r)^(expo r-1)=1/2 := by
    dsimp [tau,expo];rw [←rpow_mul (by norm_num)];field_simp
  have ecal : (eta r)^(expo r-1)=3/5 := by
    dsimp [eta,expo];rw [←rpow_mul (by norm_num)];field_simp
  let U := 1+(1-theta r)*tau r+(eta r)^2
  have θpos : 0<theta r := div_pos rp r1
  have θeq : (1-theta r)*(r+1)=1 := by dsimp [theta];field_simp
  have dpos : 0<1-theta r := by dsimp [theta];rw [sub_pos,div_lt_one r1];linarith
  have U1 : 1≤U := by dsimp [U];nlinarith only [mul_pos dpos tp,sq_nonneg (eta r)]
  have loc : Local (theta r) U := homogeneous (by linarith : 0<expo r) θpos inv U1
    (fun _ h l => one_ratio p1 p2 inv tp ep tcal ecal big two h l)
  obtain ⟨M,sz,wr⟩ := C04Tensor.physical C works θpos (by linarith) loc
  have large : (2:ℝ)^m≤2^C.length*(M:ℝ) := by exact_mod_cast sz
  have Mpos : 0<(M:ℝ) := by
    apply lt_of_not_ge
    intro neg
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:ℝ)^C.length by positivity) neg
    linarith only [hh,large,pow_pos (by norm_num : (0:ℝ)<2) m]
  have lo := Real.log_le_log (by positivity : 0<(2:ℝ)^m) large
  rw [log_mul (by positivity) Mpos.ne',log_pow,log_pow] at lo
  have up := Real.log_le_log (by positivity : 0<(M:ℝ)^2) wr
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (pow_ne_zero _ (show U ≠ 0 by linarith)),
    log_pow,log_pow,log_pow,log_pow,log_rpow Mpos] at up
  push_cast at up
  have lu := log_le_sub_one_of_pos (show 0<U by linarith)
  have step : 2*(1-theta r) * log M ≤ 2*(k:ℝ)*log 2+
      m*((1-theta r)*tau r+(eta r)^2) := by
    dsimp [U] at lu
    nlinarith only [up,mul_le_mul_of_nonneg_left lu (Nat.cast_nonneg m)]
  have lower := mul_le_mul_of_nonneg_left lo (show 0≤2*(1-theta r) by linarith)
  have scale := mul_le_mul_of_nonneg_right step r1.le
  have scale2 := mul_le_mul_of_nonneg_right lower r1.le
  nlinarith only [scale,scale2,congrArg (fun z:ℝ => (m:ℝ)*tau r*z) θeq,
    congrArg (fun z:ℝ => log M*z) θeq,congrArg (fun z:ℝ => (m:ℝ)*log 2*z) θeq,
    congrArg (fun z:ℝ => (C.length:ℝ)*log 2*z) θeq]

noncomputable def parameter (v : ℝ) := log v/log 2-1

theorem parameter_top : Tendsto parameter atTop atTop := by
  apply Filter.Tendsto.atTop_add _ (tendsto_const_nhds (x:=(-1:ℝ)))
  exact (Real.tendsto_log_atTop.atTop_mul_const' (inv_pos.mpr (Real.log_pos (by norm_num : (1:ℝ)<2)))) 

theorem scale (v : ℝ) (vp : 0<v) : tau (parameter v) = 2/v := by
  unfold tau parameter
  rw [rpow_def_of_pos (by norm_num),log_div one_ne_zero (by norm_num),log_one]
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have eq : (0-log 2)*(log v/log 2-1)=log 2-log v := by field_simp;ring
  rw [eq,exp_sub,exp_log (by norm_num),exp_log vp]

theorem correction (r : ℝ) : tau r * (18/25:ℝ)^r = (eta r)^2 := by
  dsimp [tau,eta]
  rw [←mul_rpow (by norm_num) (by norm_num)]
  rw [show (1/2:ℝ)*(18/25)=(3/5:ℝ)*(3/5) by norm_num,mul_rpow (by norm_num) (by norm_num),pow_two]

theorem decays : Tendsto (fun r : ℝ => (r+1)*(18/25:ℝ)^r) atTop (𝓝 0) := by
  let c := -log (18/25)
  have cp : 0<c := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  have ct : Tendsto (fun r : ℝ => r*c) atTop atTop := tendsto_id.atTop_mul_const' cp
  have t1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ct
  have t0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp ct
  have zz := (t1.const_mul c⁻¹).add t0
  simp only [mul_zero,add_zero] at zz
  apply zz.congr
  intro r
  simp only [Function.comp_apply,pow_one,pow_zero,one_mul,id_eq]
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<18/25),show log (18/25)*r = -(r*c) by dsimp [c];ring]
  field_simp [cp.ne'];ring

theorem finite_sparse {m k : ℕ} (hk : 0<k) (hm : 0<m)
    (adm : let r := parameter ((m:ℝ)/k); 10<r ∧ (99/100:ℝ)≤(1/16:ℝ)^(expo r-1) ∧ (2:ℝ)^(2-2*theta r)≤101/100) :
    let r := parameter ((m:ℝ)/k)
    (((m:ℝ)-C03Rate.optimum m k)*log 2)/k - log ((m:ℝ)/k) ≤ 1+(r+1)*(18/25:ℝ)^r := by
  let r := parameter ((m:ℝ)/k)
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨C,eq,works⟩ := C03Rate.attains m k
  have all (u) : Can (withCache (Aff _) C) k (pairQ m u) := by
    obtain ⟨i,hi,hc⟩ := works u
    exact C02Envelope.pad (cacheClosed (affClosed _) C) hi hc
  have bound := operational adm.1 adm.2.1 adm.2.2 C all
  rw [eq] at bound
  have tc : (m:ℝ)*tau r = 2*k := by
    rw [scale _ (div_pos mp kp)];field_simp
  have logid : (r+1)*log 2=log ((m:ℝ)/k) := by dsimp [r,parameter];field_simp
  rw [←correction r] at bound
  change _ ≤ 1+(r+1)*(18/25:ℝ)^r
  rw [sub_le_iff_le_add,div_le_iff₀ kp]
  nlinarith only [bound,tc,congrArg (fun z:ℝ => z*((r+1)*(18/25:ℝ)^r)) tc,
    congrArg (fun z:ℝ => (k:ℝ)*z) logid]

/-- End-to-end upper second coefficient for all positive sparse sequences, from
    the actual optimum, with no combinatorial or asymptotic hypothesis on that optimum. -/
theorem sparse_operational_converse (m k : ℕ → ℕ)
    (posit : ∀ᶠ i in atTop, 0<k i ∧ 0<m i)
    (sparse : Tendsto (fun i => (m i:ℝ)/k i) atTop atTop)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i : ℕ in atTop,
      (((m i:ℝ)-C03Rate.optimum (m i) (k i))*log 2)/(k i) -
        log ((m i:ℝ)/k i) ≤ 1+ε := by
  have par := parameter_top.comp sparse
  have ad := par.eventually admissible
  have small := (decays.comp par).eventually_le_const he
  filter_upwards [ad,posit,small] with i hc hp err
  exact (finite_sparse hp.1 hp.2 hc).trans (by simpa [Function.comp_def] using add_le_add_left err 1)

#print axioms sparse_operational_converse
#print axioms operational
end C04SparseConverse
