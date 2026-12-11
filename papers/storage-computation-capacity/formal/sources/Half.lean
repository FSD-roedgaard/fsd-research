import PeakCost
import Schedule
import Rate
import Mathlib.Analysis.SpecificLimits.Basic

namespace C04Half
open C01 C01Lift C04Fiber C04Walsh C04Algebra C04Endpoint C04Schedule C04PeakCost C04Rate
open Filter
open scoped Topology

/-- On the selected length subsequence, a fixed deficit in the AND fraction
forces at least one retained Boolean cell per block. -/
theorem retained (u n k : ℕ) (nn : 2≤n)
    (deg : 1+iterations u < block u)
    (slack : 2*k+(costExp u+2)*n ≤ block u*n)
    (C : List (Wire (Cube (pairN (block u*n)))))
    (work : ∀ c, Budget (withCache (Aff _) C) k (pairQ (block u*n) c)) :
    n ≤ C.length := by
  classical
  have np : 0<n := by omega
  have pos : 0 < block u := by unfold block; exact pow_pos (scale_pos _) _
  have gd : n+iterations u*n < block u*n := by
    simpa only [Nat.add_mul,one_mul] using Nat.mul_lt_mul_of_pos_right deg np
  let m:=block u*n
  have small := C04PeakCost.finite (t:=n) (n:=iterations u*n) C work (base_gt u) (base_le u)
      (Nat.mul_pos pos np) gd (grid_threshold u n)
  have bn : 0 < base u := lt_trans zero_lt_one (base_gt _)
  have e1 := schedule_epsilon u n
  have norm := @schedule_norm u n
  have ratio : (2:ℝ)^(2*k)/2^m * (2:ℝ)^(costExp u*n) ≤ 1/(4:ℝ)^n := by
    have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) slack
    have eq : (4:ℝ)^n = (2:ℝ)^(2*n) := by rw [pow_mul];norm_num
    rw [eq]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add,←pow_add]
    convert p using 2 <;> dsimp [m] <;> ring
  have up := small.trans (add_le_add e1 ((mul_le_mul_of_nonneg_left norm (by positivity)).trans ratio))
  apply le_of_not_gt
  intro h
  have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_of_lt h)
  have npos : 0<(2:ℝ)^n := by positivity
  have cp : 0<(2:ℝ)^C.length := by positivity
  have bound : 1/(2:ℝ)^n ≤ 3/(4:ℝ)^n := by
    calc
      _ ≤ 1/(2:ℝ)^C.length := one_div_le_one_div_of_le cp p
      _ ≤ _ := by
        rw [one_div,←inv_pow]
        convert up using 1 <;> ring
  have sq : (4:ℝ)^n = ((2:ℝ)^n)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  rw [sq] at bound
  have bad := (div_le_div_iff₀ npos (sq_pos_of_pos npos)).mp bound
  have low := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) nn
  nlinarith

theorem positive (a : ℝ) (ha : 0≤a) (hh : a<1/2) : 0 < rate a ha := by
  have gp : 0<1-2*a := by linarith
  obtain ⟨d,hd⟩:=exists_nat_gt ((1-2*a)⁻¹)
  obtain ⟨u,hu,deg⟩:=choose_schedule d
  let M := block u
  have bp : 0<M := by dsimp [M,block];exact pow_pos (scale_pos _) _
  have hM : 0<(M:ℝ) := by exact_mod_cast bp
  have key : ((costExp u+2:ℕ):ℝ) ≤ (1-2*a)*M := by
    have hd' := (inv_lt_iff_one_lt_mul₀ gp).mp hd
    have hu' : (d:ℝ)*(costExp u+2:ℕ) ≤ M := by exact_mod_cast hu
    have q := mul_le_mul_of_nonneg_left hu' gp.le
    have r := mul_le_mul_of_nonneg_right hd'.le (show 0≤((costExp u+2:ℕ):ℝ) by positivity)
    nlinarith only [q,r]
  have eventually : ∀ᶠ n : ℕ in atTop, 1/(M:ℝ) ≤ C03Dense.used a (M*n)/(M*n:ℕ) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have np : 0<n := by omega
    let k:=⌊a*(M*n:ℕ)⌋₊
    have hi : (k:ℝ)≤a*(M*n:ℕ) := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _))
    have slack : 2*k+(costExp u+2)*n≤M*n := by
      have e := mul_le_mul_of_nonneg_right key (Nat.cast_nonneg (α:=ℝ) n)
      exact_mod_cast (show (2:ℝ)*k+(costExp u+2:ℕ)*n ≤ (M*n:ℕ) by push_cast at *;nlinarith only [hi,e])
    obtain ⟨C,l,works⟩:=C03Rate.attains (M*n) k
    have lower := retained u n k hn deg slack C works
    rw [l] at lower
    apply (div_le_div_iff₀ hM (Nat.cast_pos.mpr (Nat.mul_pos bp np))).mpr
    change 1*((M*n:ℕ):ℝ) ≤ (C03Rate.optimum (M*n) k:ℝ)*M
    push_cast
    have h := mul_le_mul_of_nonneg_right (show (n:ℝ)≤C03Rate.optimum (M*n) k by exact_mod_cast lower) hM.le
    linarith only [h]
  have divg : Tendsto (fun n : ℕ=>M*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n bp) tendsto_id
  have lim := (rate_limit a ha).comp divg
  have v := le_of_tendsto_of_tendsto tendsto_const_nhds lim eventually
  exact lt_of_lt_of_le (one_div_pos.mpr hM) v

theorem all_flip (m) (s : Cube m) : addMask m (flip m (origin m)) s = flip m s := by
  induction m with
  | zero => cases s; rfl
  | succ m ih => obtain ⟨a,s⟩:=s; cases a <;> simp [addMask,C04Walsh.flip,origin,ih]

theorem one_cell (m k : ℕ) (hk : m/2≤k) : C03Rate.optimum m k ≤ 1 := by
  let p := pairQ m (flip m (origin m))
  apply C03Rate.minimal
  refine ⟨[p],rfl,?_⟩
  intro s
  apply (pair_single_cache_iff m s p k).mpr
  by_cases hw : active m s ≤ k
  · exact Or.inl hw
  · have w:=flipwt m s
    right
    refine ⟨active m (flip m s),by omega,?_⟩
    dsimp only [p]
    rw [pair_xor,all_flip]
    exact pairCan m (flip m s)

theorem zero (a : ℝ) (ha : 0≤a) (hh : 1/2≤a) : rate a ha = 0 := by
  have hi (m : ℕ) : C03Dense.used a m ≤ 1 := by
    change (C03Rate.optimum m ⌊a*m⌋₊ : ℝ)≤1
    norm_cast
    apply one_cell
    apply Nat.le_floor
    have i := Nat.mul_div_le m 2
    have j : (2:ℝ)*(m/2:ℕ) ≤ m := by exact_mod_cast (by omega : 2*(m/2)≤m)
    have l:=mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m)
    linarith
  have lo : 0 ≤ rate a ha := le_of_tendsto_of_tendsto tendsto_const_nhds (rate_limit a ha)
    (Eventually.of_forall (fun n => by unfold C03Dense.used; positivity))
  have up : rate a ha ≤ 0 := le_of_tendsto_of_tendsto (rate_limit a ha) tendsto_one_div_atTop_nhds_zero_nat
    (Eventually.of_forall (fun n => div_le_div_of_nonneg_right (hi n) (Nat.cast_nonneg n)))
  exact le_antisymm up lo

/-- Exact zero-rate threshold for the unrestricted operational dense storage rate. -/
theorem threshold (a : ℝ) (ha : 0≤a) : rate a ha=0 ↔ 1/2 ≤ a := by
  refine ⟨?_,zero a ha⟩
  intro z
  by_contra! h
  have hp:=positive a ha h
  linarith
#print axioms zero
#print axioms threshold
#print axioms retained
#print axioms positive
end C04Half
