import Walsh
import Mathlib.Data.Nat.Choose.Basic

namespace C04Algebra
open C01 C01Lift C04Fiber C04Walsh Finset
open scoped BigOperators Classical

def Cert (m : ℕ) (f : Cube m → ℝ) (d : ℕ) (W : ℝ) : Prop :=
  ∃ a : Cube m → ℝ, (∀ x, f x=∑ s, a s*ch m s x) ∧
    (∀ s, d<active m s → a s=0) ∧ (∑ s, 2^(active m s)*|a s|) ≤ W

theorem mono {m f d W d' W'} (h : Cert m f d W) (hd : d≤d') (hW : W≤W') : Cert m f d' W' := by
  obtain ⟨a,hf,hb,hn⟩:=h
  exact ⟨a,hf,fun s hs => hb s (lt_of_le_of_lt hd hs),hn.trans hW⟩

theorem eqfun {m f g d W} (h : Cert m f d W) (eq : ∀ x, f x=g x) : Cert m g d W := by
  rw [←funext eq]; exact h

theorem weight_nonneg {m f d W} (h : Cert m f d W) : 0≤W := by
  obtain ⟨_,_,_,hn⟩:=h
  exact (sum_nonneg fun i _ => by positivity).trans hn

theorem constant (m) (v : ℝ) : Cert m (fun _ => v) 0 |v| := by
  classical
  use fun u => if u=origin m then v else 0
  constructor
  · intro x; simp [ite_mul,ch_zero]
  constructor
  · intro s h
    by_cases e:s=origin m
    · rw [e,active_origin] at h; omega
    · simp [e]
  · simp [apply_ite abs,mul_ite,active_origin]

theorem charCert (m) (t : Cube m) : Cert m (ch m t) (active m t) ((2:ℝ)^(active m t)) := by
  classical
  use fun u => if u=t then 1 else 0
  constructor
  · intro x; simp [ite_mul]
  constructor
  · intro s h; have ne:s≠t := by intro eq; subst s; omega
    simp [ne]
  · simp [apply_ite abs,mul_ite]

theorem add {m f g d e W V} (h : Cert m f d W) (j : Cert m g e V) :
    Cert m (fun x => f x+g x) (max d e) (W+V) := by
  obtain ⟨a,ha,ba,wa⟩:=h; obtain ⟨b,hb,bb,wb⟩:=j
  refine ⟨fun s => a s+b s,?_,?_,?_⟩
  · intro x; simp [ha,hb,add_mul,sum_add_distrib]
  · intro s hs; simp [ba s (lt_of_le_of_lt (le_max_left _ _) hs),bb s (lt_of_le_of_lt (le_max_right _ _) hs)]
  · calc
      _ ≤ ∑ s, 2^active m s *(|a s|+|b s|) := sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
      _ ≤ _ := by simp only [mul_add,sum_add_distrib]; exact add_le_add wa wb

theorem scale {m f d W} (v : ℝ) (h : Cert m f d W) :
    Cert m (fun x => v*f x) d (|v| *W) := by
  obtain ⟨a,ha,ba,wa⟩:=h
  refine ⟨fun s => v*a s,?_,?_,?_⟩
  · intro x; simp [ha,mul_sum,mul_assoc]
  · intro s hs; simp [ba s hs]
  · calc
      _ = |v| * ∑ s, 2^active m s*|a s| := by rw [mul_sum];apply sum_congr rfl;intro s _;rw [abs_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left wa (abs_nonneg _)

theorem subweight (m) (u v : Cube m) : active m (addMask m u v) ≤ active m u+active m v := by
  induction m with
  | zero => simp [active,addMask]
  | succ m ih => obtain ⟨a,u⟩:=u; obtain ⟨b,v⟩:=v; have h:=ih u v
                 cases a <;> cases b <;> simp [active,addMask] <;> omega

theorem mul {m f g d e W V} (h : Cert m f d W) (j : Cert m g e V) :
    Cert m (fun x => f x*g x) (d+e) (W*V) := by
  obtain ⟨a,ha,ba,wa⟩:=h; obtain ⟨b,hb,bb,wb⟩:=j
  refine ⟨fun s => ∑ u, a u*b (addMask m u s),?_,?_,?_⟩
  · intro x
    change f x * g x = _
    rw [ha,hb,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm (s:=univ) (t:=univ) (f:= fun s u => a u*b (addMask m u s)*ch m s x)]
    apply sum_congr rfl;intro u _
    rw [←sum_add m u (fun s=>a u*b (addMask m u s)*ch m s x)]
    simp only [plus_invol,ch_add]
    apply sum_congr rfl;intro v _;ring
  · intro s hs
    apply sum_eq_zero
    intro u _
    by_cases hh : d<active m u
    · simp [ba u hh]
    · have w:=subweight m u (addMask m u s)
      rw [plus_invol] at w
      rw [bb (addMask m u s) (by omega),mul_zero]
  · calc
      _ ≤ ∑ s, ∑ u, 2^active m s*|a u*b (addMask m u s)| := by
        apply sum_le_sum;intro s _
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ u, ∑ s, 2^active m (addMask m u s)*|a u*b s| := by
        rw [sum_comm];apply sum_congr rfl;intro u _
        rw [←sum_add m u (fun s=>2^active m s*|a u*b (addMask m u s)|)]
        simp only [plus_invol]
      _ ≤ ∑ u, ∑ s, (2^active m u*|a u|)*(2^active m s*|b s|) := by
        apply sum_le_sum;intro u _;apply sum_le_sum;intro s _
        have pw:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (subweight m u s)
        rw [pow_add] at pw
        rw [abs_mul]
        convert mul_le_mul_of_nonneg_right pw (mul_nonneg (abs_nonneg (a u)) (abs_nonneg (b s))) using 1 <;> ring
      _ = (∑ u, 2^active m u*|a u|)*(∑ s, 2^active m s*|b s|) := by rw [sum_mul];simp_rw [mul_sum]
      _ ≤ _ := mul_le_mul wa wb (sum_nonneg (fun _ _ => by positivity)) ((sum_nonneg (fun _ _ => by positivity)).trans wa)

theorem lift {m f d W} (h : Cert m f d W) :
    Cert (m+1) (fun x => f x.2) d W := by
  obtain ⟨a,ha,ba,wa⟩:=h
  let a' : Cube (m+1) → ℝ := fun u => if u.1 then 0 else a u.2
  refine ⟨a',?_,?_,?_⟩
  · rintro ⟨b,x⟩
    change f x=∑ u : Bool × Cube m, _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp [a',ch,ha]
  · rintro ⟨b,u⟩ hu; cases b <;> simp [a',active] at hu ⊢; exact ba u hu
  · change (∑ u : Bool × Cube m, _) ≤ W
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simpa [a',active] using wa

theorem active_cert (m) : Cert m (fun x => (active m x : ℝ)) 1 ((3:ℝ)/2*m) := by
  induction m with
  | zero =>
    norm_num only [active,Nat.cast_zero,mul_zero]
    exact mono (constant 0 0) (by decide) (by norm_num)
  | succ m ih =>
    let h := charCert (m+1) (true,origin m)
    have head : Cert (m+1) (fun (x:Cube (m+1)) => if x.1 then (1:ℝ) else 0) 1 (3/2) := by
      have q:=add (constant (m+1) (1/2)) (scale (-(1/2):ℝ) h)
      apply eqfun (mono q (by simp [active,active_origin]) (by norm_num [active,active_origin,abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)]))
      rintro ⟨b,x⟩
      cases b <;> norm_num [ch,ch_zero]
    have hj := add head (lift ih)
    apply eqfun (mono hj (by simp) (by push_cast;ring_nf;exact le_rfl))
    rintro ⟨b,x⟩; cases b <;> simp [active] <;> ring

#print axioms mul
#print axioms active_cert
end C04Algebra
