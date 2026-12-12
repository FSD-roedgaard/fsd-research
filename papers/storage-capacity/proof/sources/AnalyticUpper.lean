import TypeTerm
import Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

namespace C04AnalyticUpper
open C04Rate Real Filter
open scoped Topology

def VolumeUpper : Prop := ∀ m k : Nat, k≤m →
   (C03Rate.optimum m k:ℝ)*log 2 ≤ (m:ℝ)*log 2-log (m.choose k:ℝ)+log ((m:ℝ)+1)+log 2

noncomputable def ent (p : ℝ) : ℝ :=
   p * log (2*p) + (1-p)*log (2*(1-p))

theorem finite {m k : Nat} (hw : VolumeUpper) (h1 : 0<k) (h2 : k<m) :
   (C03Rate.optimum m k:ℝ)*log 2 ≤ (m:ℝ)*ent ((k:ℝ)/m)+2*log ((m:ℝ)+1)+log 2 := by
  let d:=m-k
  have ek : d+k=m := by dsimp [d];omega
  have mp : (0:ℝ)<m := by exact_mod_cast (h1.trans h2)
  have kp : (0:ℝ)<k := by exact_mod_cast h1
  have dp : (0:ℝ)<d := by exact_mod_cast (Nat.sub_pos_of_lt h2)
  have bp : (0:ℝ)<m.choose k := by exact_mod_cast Nat.choose_pos h2.le
  have t : (m:ℝ)^m ≤ (m+1:ℝ)*(m.choose k:ℝ)*(k:ℝ)^k*(d:ℝ)^d := by
    exact_mod_cast C04Type.choose_type m k h2
  have h := Real.log_le_log (by positivity : (0:ℝ)<(m:ℝ)^m) t
  rw [log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) bp.ne'] at h
  simp only [log_pow] at h
  have hd : (d:ℝ)+(k:ℝ)=m := by exact_mod_cast ek
  have sp : 1-(k:ℝ)/m=(d:ℝ)/m := by apply (eq_div_iff mp.ne').2; rw [sub_mul,div_mul_cancel₀ _ mp.ne'];linarith
  have el : (m:ℝ)*ent ((k:ℝ)/m) =
        (m:ℝ)*log 2+(k:ℝ)*log k+(d:ℝ)*log d-(m:ℝ)*log m := by
    unfold ent; rw [sp,log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),
      log_div kp.ne' mp.ne',log_div dp.ne' mp.ne']
    field_simp [mp.ne']; rw [←hd]; ring
  rw [el]
  linarith [hw m k h2.le]

theorem quadratic (p : ℝ) (hp : 0<p) (hu : p<1) : ent p≤(1-2*p)^2 := by
  have a := log_le_sub_one_of_pos (show 0<2*p by positivity)
  have b := log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr hu))
  have e := mul_le_mul_of_nonneg_left a hp.le
  have f := mul_le_mul_of_nonneg_left b (show 0≤1-p by linarith)
  unfold ent; nlinarith [e,f]

theorem floor_limit (a : ℝ) (ha : 0≤a) :
   Tendsto (fun m : Nat => (⌊a*m⌋₊:ℝ)/m) atTop (𝓝 a) := by
  have lo : Tendsto (fun m : Nat => a - 1/(m:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:Nat)] with m hm
    have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    apply (le_div_iff₀ mp).2
    rw [sub_mul,div_mul_cancel₀ _ mp.ne']; linarith [Nat.lt_floor_add_one (a*m)]
  · filter_upwards [eventually_ge_atTop (1:Nat)] with m hm
    have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    apply (div_le_iff₀ mp).2; exact Nat.floor_le (mul_nonneg ha mp.le)

theorem log_fraction : Tendsto (fun m : Nat => log ((m:ℝ)+1)/m) atTop (𝓝 0) := by
  have grow : Tendsto (fun m : Nat => (m:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp grow
  simpa [Function.comp_def] using h

theorem entropy_upper (hw : VolumeUpper) (a : ℝ) (ha : 0<a) (hu : a<1) :
    rate a ha.le≤ent a/log 2 := by
  let p := fun m : Nat => (⌊a*m⌋₊:ℝ)/m
  have hp : Tendsto p atTop (𝓝 a) := floor_limit a ha.le
  have hv : ContinuousAt ent a := by
    have diff : 0<1-a := sub_pos.mpr hu
    unfold ent
    fun_prop (disch := positivity)
  have he := hv.tendsto.comp hp
  have hlog := tendsto_const_div_atTop_nhds_zero_nat (log 2)
  have bound : Tendsto (fun m : Nat => (ent (p m) + 2*(log ((m:ℝ)+1)/m) + log 2/m)/log 2)
      atTop (𝓝 (ent a/log 2)) := by
    simpa only [mul_zero,add_zero,Function.comp_apply] using
      ((he.add (log_fraction.const_mul 2)).add hlog).div_const (log 2)
  apply le_of_tendsto_of_tendsto (rate_limit a ha.le) bound
  filter_upwards [eventually_ge_atTop (1:Nat), hp.eventually (lt_mem_nhds ha),
                  hp.eventually (gt_mem_nhds hu)] with m hm hl hr
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have kp : 0<⌊a*m⌋₊ := by
    by_cases zero : ⌊a*m⌋₊=0
    · change 0<(⌊a*m⌋₊:ℝ)/m at hl
      simp [zero] at hl
    · exact Nat.pos_of_ne_zero zero
  have le : ⌊a*m⌋₊<m := by
    change (⌊a*m⌋₊:ℝ)/m<1 at hr
    rw [div_lt_iff₀ mp,one_mul] at hr;exact_mod_cast hr
  have hf := finite hw kp le
  change (C03Rate.optimum m ⌊a*m⌋₊ : ℝ)/m ≤ _
  have lpos := log_pos (by norm_num : 1<(2:ℝ))
  apply (le_div_iff₀ lpos).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ mp).2
  dsimp only [p]
  rw [add_mul,add_mul,div_mul_cancel₀ _ mp.ne',mul_assoc,div_mul_cancel₀ _ mp.ne']
  linarith only [hf]

theorem near_half_upper (hw : VolumeUpper) (a : ℝ) (ha : 0<a) (hu : a<1) :
    rate a ha.le≤(1-2*a)^2/log 2 :=
  (entropy_upper hw a ha hu).trans (div_le_div_of_nonneg_right (quadratic a ha hu)
       (log_pos (by norm_num : 1<(2:ℝ))).le)

#print axioms entropy_upper
#print axioms near_half_upper
end C04AnalyticUpper

namespace C04AnalyticUpper
open Real

/-- Bound with the sharp asymptotic entropy-side coefficient. The exact rate
need not attain this coefficient. -/
theorem sharpen (a : ℝ) (ha : 0<a) (hh : a≤1/2) :
    ent a ≤ (1-2*a)^2/(4*a) := by
  let g:=1-2*a
  have g0 : 0≤g := by dsimp [g];linarith
  have lt : g<1 := by dsimp [g];linarith
  have pos : 0<1-g := by linarith
  have pos' : 0<1+g := by linarith
  have a1 : 2*a=1-g := by dsimp [g];ring
  have a2 : 2*(1-a)=1+g := by dsimp [g];ring
  have pp := log_le_sub_one_of_pos (mul_pos pos pos')
  rw [log_mul pos.ne' pos'.ne'] at pp
  have l1 := log_le_sub_one_of_pos pos'
  have l2 := one_sub_inv_le_log_of_pos pos
  have diff : log (1+g)-log (1-g) ≤ g+g/(1-g) := by
    have e : (1-g)⁻¹-1=g/(1-g) := by field_simp
    linarith
  have v := mul_le_mul_of_nonneg_left diff g0
  have identity : 2*ent a = (log (1-g)+log (1+g)) + g*(log (1+g)-log (1-g)) := by
    unfold ent; rw [a1,a2]; dsimp [g]; ring
  have first : log (1-g)+log (1+g) ≤ -(g^2) := by
    calc
      _ ≤ (1-g)*(1+g)-1 := pp
      _ = _ := by ring
  have estimate : 2*ent a ≤ g*(g/(1-g)) := by
    rw [identity]
    calc
      _ ≤ -(g^2)+g*(g+g/(1-g)) := add_le_add first v
      _ = _ := by ring
  have exact_bound : g*(g/(1-g))=g^2/(2*a) := by rw [a1];ring
  rw [exact_bound] at estimate
  change ent a≤g^2/(4*a)
  have p : 0<2*a := by positivity
  have h := (le_div_iff₀ p).mp estimate
  apply (le_div_iff₀ (by positivity)).2
  linarith

#print axioms sharpen
end C04AnalyticUpper
