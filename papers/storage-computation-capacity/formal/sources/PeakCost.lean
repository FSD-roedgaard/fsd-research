import Algebra
import Endpoint

namespace C04PeakCost
open C01 C01Lift C04Fiber C04Walsh C04Algebra C04Endpoint Finset
open scoped BigOperators Classical

theorem roots_cost (m t : ℕ) : Cert m (fun x => roots (active m x) t) t ((2*m+t).choose t : ℝ) := by
  induction t with
  | zero => simpa [roots] using constant m 1
  | succ t ih =>
    let c : ℝ := -((t:ℝ)+1)⁻¹
    have tp : (0:ℝ)<t+1 := by positivity
    have h1 := add (constant m 1) (scale c (active_cert m))
    have g : Cert m (fun x => 1-(active m x:ℝ)/((t:ℝ)+1)) 1 (1+2*m/((t:ℝ)+1)) := by
      refine eqfun (mono h1 (by simp) ?_) ?_
      · dsimp [c];rw [abs_neg,abs_of_pos (inv_pos.mpr tp),abs_one]
        rw [←div_eq_inv_mul]
        apply add_le_add_left
        apply div_le_div_of_nonneg_right _ tp.le
        nlinarith [show (0:ℝ)≤m by positivity]
      · intro x;dsimp [c];ring
    refine eqfun (mono (mul ih g) (by omega) ?_) ?_
    · have raw := Nat.succ_mul_choose_eq (2*m+t) t
      have hr : (2*(m:ℝ)+t+1)*((2*m+t).choose t:ℝ) =
          ((2*m+(t+1)).choose (t+1):ℝ)*((t:ℝ)+1) := by
        push_cast [Nat.add_assoc] at *; exact_mod_cast raw
      rw [show (1:ℝ)+2*m/((t:ℝ)+1)=(2*m+t+1)/(t+1) by field_simp;ring]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ tp).mpr
      linarith only [hr]
    · intro x;rfl

theorem cheb_cost {m} {f : Cube m → ℝ} (c : Cert m f 1 (9/2)) (n : ℕ) :
    Cert m (fun x => cheb (f x) n) n ((10:ℝ)^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [cheb] using constant m 1
  | one => exact mono c le_rfl (by norm_num)
  | more n ih ih' =>
    have z:=add (scale 2 (mul c ih')) (scale (-1) ih)
    refine eqfun (mono z (by omega) ?_) ?_
    · norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2),abs_neg,abs_one,one_mul]
      have pos := (pow_nonneg (by norm_num : (0:ℝ)≤10) n)
      rw [pow_succ (10:ℝ) (n+1),pow_succ (10:ℝ) n]
      linarith
    · intro x;simp [cheb];ring

theorem root_weight (m : ℕ) (u : Cube m) (h : active m u=0) : u=origin m := by
  induction m with
  | zero => cases u; rfl
  | succ m ih => obtain ⟨a,u⟩:=u;cases a <;> simp [active,origin] at h ⊢
                 exact congrArg (Prod.mk false) (ih u h)

theorem cost {m t n:ℕ} {B:ℝ} (bm : 1<B) (bl : B≤2) (mp : 0<m) :
    Cert m (fun x => peak m t n B (active m x)) (t+n)
      (((2*m+t).choose t : ℝ)*(10:ℝ)^n) := by
  have bp : 0<B := by linarith
  have mm : (0:ℝ)<m := by exact_mod_cast mp
  have invl : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ bm.le
  have cp := clip_gt bm
  have cup : clip B ≤ 3/2 := by dsimp [clip];linarith
  have lin : Cert m (fun x => clip B-2*(active m x:ℝ)/m) 1 (9/2) := by
    have q:=add (constant m (clip B)) (scale ((-2:ℝ)/m) (active_cert m))
    refine eqfun (mono q (by decide) ?_) ?_
    · rw [abs_of_nonneg (by linarith : 0≤clip B),abs_div,abs_of_pos mm]
      norm_num only [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have eq : ((2:ℝ)/m)*((3/2)*m)=3 := by field_simp;ring
      rw [eq];linarith
    · intro x;ring
  have all:=mul (roots_cost m t) (cheb_cost lin n)
  have pos := pow_pos bp n
  have geo : 1 ≤ cheb (clip B) n := by
    rw [cheb_at_clip bp.ne']
    rw [inv_pow]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_of_mul_le_mul_right _ pos)
    rw [add_mul, inv_mul_cancel₀ pos.ne']
    nlinarith [sq_nonneg (B^n-1)]
  have rr := scale ((cheb (clip B) n)⁻¹) all
  refine eqfun (mono rr le_rfl ?_) ?_
  · apply mul_le_of_le_one_left (by positivity)
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ geo
  · intro x;unfold peak;ring

theorem finite {m t n k:ℕ} {B:ℝ} (C : List (Wire (Cube (pairN m))))
    (work : ∀ c, Budget (withCache (Aff _) C) k (pairQ m c))
    (bm : 1<B) (bl : B≤2) (mp : 0<m) (bd : t+n<m)
    (cross : (clip B-1)*(m:ℝ)≤2*t) :
    (2:ℝ)⁻¹ ^ C.length ≤ 2*(m.choose t:ℝ)/B^n+
      ((2:ℝ)^(2*k)/2^m)*(((2*m+t).choose t:ℝ)*10^n) := by
  obtain ⟨a,af,band,norm⟩:=cost (t:=t) (n:=n) bm bl mp
  have eq₀ := af (origin m)
  simp only [active_origin,Nat.cast_zero,peak_zero (by linarith : 0<B),chz,mul_one] at eq₀
  let e := 2*(m.choose t:ℝ)/B^n
  have en : 0≤e := by dsimp [e];positivity
  have bound (x : Cube m) (hx : x ≠ origin m) : |∑ t, a t*ch m t x| ≤ e := by
    rw [←af x]
    exact peak_grid bm mp cross (Nat.pos_of_ne_zero (fun h => hx (root_weight m x h))) (activeLe m x)
  have hh := C04Walsh.operational (d:=t+n) C work a e en eq₀.symm bound bd band
  have pw : 0 < (2:ℝ)^C.length := by positivity
  rw [inv_pow]
  apply (inv_le_iff_one_le_mul₀ pw).mpr
  calc
    1 ≤ 1+e := by linarith
    _ ≤ _ := hh
    _ ≤ _ := by
      rw [mul_comm (2^C.length)]
      apply mul_le_mul_of_nonneg_right _ pw.le
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left norm (by positivity)
#print axioms roots_cost
#print axioms cheb_cost
#print axioms cost
#print axioms finite
end C04PeakCost
