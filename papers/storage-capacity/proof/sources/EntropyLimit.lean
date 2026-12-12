import AnalyticUpper
import Upper
import Universal

/-! From the finite moment on the actual C01 optimum to the limiting capacity.
The finite upper bound is obtained by the physical covering construction. -/
namespace C06Limit
open C01 C04Fiber C04Rate C04AnalyticUpper Real Filter Finset
open scoped Topology
noncomputable section

def FiniteMoment : Prop :=
  ∀ (m k : ℕ) (r : ℝ), 1 ≤ r →
  (2:ℝ)^m * ((4:ℝ)^(1-r))^k ≤
    (2:ℝ)^(C03Rate.optimum m k) * (1+(4:ℝ)^(1-r))^m

theorem tilt (q : ℝ) (hp : 0<q) (hu : q≤1) :
    ∃ r : ℝ, 1≤r ∧ (4:ℝ)^(1-r)=q := by
  have h4 := Real.log_pos (by norm_num : (1:ℝ)<4)
  refine ⟨1-Real.log q/Real.log 4,?_,?_⟩
  · have le := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le hu) h4.le
    linarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  rw [show log 4 * (1-(1-log q/log 4))=log q by field_simp [h4.ne']]
  exact Real.exp_log hp

theorem finite_dual (lower : FiniteMoment) (a q : ℝ)
    (ha : 0≤a) (hp : 0<q) (hu : q≤1) (m : ℕ) :
    m*(log 2+a*log q-log (1+q)) ≤ C03Dense.used a m * log 2 := by
  let k:=⌊a*m⌋₊
  obtain ⟨r,hr,eval⟩:=tilt q hp hu
  have h:=lower m k r hr
  rw [eval] at h
  have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^m*q^k) h
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow] at hlog
  have klt : (k:ℝ) ≤ a*m := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg m))
  have ls := mul_le_mul_of_nonpos_right klt (Real.log_nonpos hp.le hu)
  change _ ≤ (C03Rate.optimum m k : ℝ)* log 2
  nlinarith only [hlog,ls]

theorem dual (lower : FiniteMoment) (a q : ℝ)
    (ha : 0≤a) (hp : 0<q) (hu : q≤1) :
    (log 2+a*log q-log (1+q))/log 2 ≤ rate a ha := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (rate_limit a ha)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  apply (le_div_iff₀ hm0).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : 1<(2:ℝ)))).mpr
  simpa only [mul_comm _ (m:ℝ)] using finite_dual lower a q ha hp hu m

theorem zero_upper (n : ℕ) : C03Rate.optimum n 0 ≤ n := by
  classical
  apply C03Rate.minimal (C03Compile.compile
    (fun i j : Fin n => if i=j then (1:HammingUpper.F) else 0) ?_)
  intro w
  refine ⟨w,∅,by simp,?_⟩
  intro i
  simp [Finset.sum_ite_eq', mul_ite]

theorem at_zero (lower : FiniteMoment) :
    rate 0 (by norm_num) = 1 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply le_antisymm
  · have h := (C03Dense.rate_exists 0 (by norm_num)).choose_spec.2 1 (by norm_num)
    have u : (C03Rate.optimum 1 0:ℝ) ≤ 1 := by exact_mod_cast zero_upper 1
    change rate 0 (by norm_num) ≤ C03Dense.used 0 1 / (1:ℕ) at h
    simpa [C03Dense.used] using h.trans (by simpa [C03Dense.used] using u :
      C03Dense.used 0 1 / (1:ℕ) ≤ (1:ℝ))
  · by_contra! h
    let d := (1-rate 0 (by norm_num))*log 2
    have hd : 0<d := mul_pos (sub_pos.mpr h) hl
    let q := min 1 (d/2)
    have hp : 0<q := lt_min (by norm_num) (by positivity)
    have hu : q≤1 := min_le_left _ _
    have small : q<d := (min_le_right (1:ℝ) (d/2)).trans_lt (by linarith)
    have v := (div_le_iff₀ hl).mp (dual lower 0 q (by norm_num) hp hu)
    have b := Real.log_le_sub_one_of_pos (by positivity : 0<1+q)
    dsimp [d] at small
    linarith

theorem positive (lower : FiniteMoment) (a : ℝ) (ha : 0<a) (hu : a≤1/2) :
    rate a ha.le = ent a / log 2 := by
  have hi : a<1 := by linarith
  apply le_antisymm (entropy_upper C04Upper.log_upper a ha hi)
  have hp : 0<1-a := sub_pos.mpr hi
  let q:=a/(1-a)
  have qp : 0<q := div_pos ha hp
  have qu : q≤1 := (div_le_iff₀ hp).mpr (by linarith)
  have e : 1+q=1/(1-a) := by dsimp [q]; field_simp
  have ident : ent a = log 2+a*log q-log (1+q) := by
    unfold ent
    rw [e,log_div one_ne_zero hp.ne',log_one,log_mul (by norm_num) ha.ne',
        log_mul (by norm_num) hp.ne']
    dsimp [q]
    rw [log_div ha.ne' hp.ne']
    ring
  rw [ident]
  exact dual lower a q ha.le qp qu

theorem from_moment (lower : FiniteMoment) (a : ℝ) (ha : 0≤a) (hu : a≤1/2) :
    rate a ha = ent a / log 2 := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [at_zero lower]
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    simp [ent,h2.ne']
  exact positive lower a h hu

#print axioms finite_dual
#print axioms from_moment
end
end C06Limit
