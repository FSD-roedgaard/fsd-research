import Signed
import Mathlib.Tactic.FieldSimp

namespace C04Walsh
open C01 C01Lift C04Fiber C04Signed Finset
open scoped BigOperators Classical

def flip : (m : ℕ) → Cube m → Cube m
 | 0, _ => ()
 | m+1, (a,s) => (!a,flip m s)

def ch : (m : ℕ) → Cube m → Cube m → ℝ
 | 0, _, _ => 1
 | m+1,(a,s),(b,t) => (if a && b then -1 else 1)*ch m s t

theorem ch_add (m) (s t u : Cube m) :
    ch m (addMask m s t) u = ch m s u * ch m t u := by
  induction m with
  | zero => simp [ch]
  | succ m ih => obtain ⟨a,s⟩:=s; obtain ⟨b,t⟩:=t; obtain ⟨c,u⟩:=u
                 cases a <;> cases b <;> cases c <;> simp [addMask,ch,ih] <;> ring

theorem ch_zero (m) (x :Cube m) : ch m (origin m) x = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨a,x⟩:=x; simp [ch,origin,ih]

theorem ch_sign (m) (u x : Cube m) : ch m u x = 1 ∨ ch m u x = -1 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih => obtain ⟨a,u⟩:=u; obtain ⟨b,x⟩:=x
                 rcases ih u x with h|h <;> cases a <;> cases b <;> simp [ch,h]

theorem flip_invol (m) (c : Cube m) : flip m (flip m c)=c := by
  induction m with
  | zero => cases c; rfl
  | succ m ih => obtain ⟨a,c⟩:=c; simp [flip,ih]

theorem plus_invol (m) (c v : Cube m) : addMask m c (addMask m c v)=v := by
  induction m with
  | zero => cases v; rfl
  | succ m ih => obtain ⟨a,c⟩:=c; obtain ⟨b,v⟩:=v
                 cases a <;> cases b <;> simp [addMask,ih]

theorem flipwt (m) (s : Cube m) : active m s + active m (flip m s)=m := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨a,s⟩:=s; have := ih s; cases a <;> simp [active,flip] <;> omega

theorem ch_flip (m) (s x : Cube m) :
    ch m (flip m s) x = ch m (flip m (origin m)) x * ch m s x := by
  induction m with
  | zero => norm_num [ch]
  | succ m ih => obtain ⟨a,s⟩:=s; obtain ⟨b,x⟩:=x
                 cases a <;> cases b <;> simp only [flip,origin,ch] <;> rw [ih s x] <;> simp

theorem ortho (m) (s t : Cube m) :
    (∑ u, ch m s u * ch m t u) = if s=t then (2:ℝ)^m else 0 := by
  classical
  induction m with
  | zero => cases s; cases t; simp [ch,Cube]
  | succ m ih =>
    obtain ⟨a,s⟩:=s; obtain ⟨b,t⟩:=t
    have zz : (((a,s) : Cube (m+1)) = (b,t)) ↔ a=b ∧ s=t := ⟨Prod.mk.inj,fun ⟨i,j⟩ => by cases i;cases j;rfl⟩
    rw [propext zz]
    change (∑ u : Bool × Cube m, _) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases a <;> cases b <;> by_cases e:s=t <;>
      simp [ch,ih,e,pow_succ,Finset.sum_neg_distrib,Prod.mk.injEq] <;> ring

theorem sum_flip (m) (f : Cube m → ℝ) :
    (∑ s, f (flip m s)) = ∑ s, f s :=
  Fintype.sum_equiv (⟨flip m,flip m,flip_invol m,flip_invol m⟩ : Cube m ≃ Cube m) _ _ (fun _ => rfl)

theorem sum_add (m) (c : Cube m) (f :Cube m → ℝ) :
    (∑ s, f (addMask m c s)) = ∑ s, f s :=
  Fintype.sum_equiv (⟨addMask m c,addMask m c,plus_invol m c,plus_invol m c⟩ : Cube m ≃ Cube m) _ _ (fun _ => rfl)

theorem chz (m) (t : Cube m) : ch m t (origin m)=1 := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨b,t⟩:=t; simp [ch,origin,ih]

theorem active_origin (m) : active m (origin m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [origin,active,ih]

/-- Normalized exact signed certificate from a low-mask Fourier polynomial. -/
theorem operational {m d k : ℕ} (C : List (Wire (Cube (pairN m))))
    (work : ∀ c, Budget (withCache (Aff _) C) k (pairQ m c))
    (a : Cube m → ℝ) (e : ℝ) (he : 0≤e)
    (at0 : ∑ t, a t = 1)
    (peak : ∀ x : Cube m, x ≠ origin m → |∑ t, a t*ch m t x| ≤ e)
    (hd : d < m) (band : ∀ t, d < active m t → a t=0) :
    1+e ≤ (2:ℝ)^C.length * (e + (2:ℝ)^(2*k)/(2:ℝ)^m * ∑ t, 2^(active m t)*|a t|) := by
  classical
  let nz := fun s : Cube m => if s=origin m then e else 0
  let p := fun (x : Cube m) => ∑ t, a t*ch m t x
  let h := fun x => e+ch m (flip m (origin m)) x*p x
  have hp : ∀ x, 0≤h x := by
    intro x
    by_cases hx : x=origin m
    · subst x
      simp [h,p,chz,at0]; linarith
    · rcases ch_sign m (flip m (origin m)) x with hh|hh <;>
        simp only [h,hh,one_mul,neg_one_mul] <;> have H:=abs_le.mp (peak x hx) <;> dsimp [p] <;> linarith
  have spec (s : Cube m) :
      (∑ x, h x * ch m s x) = (2:ℝ)^m * (nz s+a (flip m s)) := by
    have h' (x) : h x * ch m s x = e*(ch m (origin m) x*ch m s x)+
          ∑ t, a t * (ch m t x*ch m (flip m s) x) := by
      rw [ch_flip m s x]
      simp only [h,p,ch_zero,one_mul,add_mul]
      congr 1
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro t _
      ring
    simp only [h',sum_add_distrib,←mul_sum,ortho]
    rw [sum_comm]
    simp only [←mul_sum,ortho,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
    dsimp [nz]
    by_cases es : s=origin m <;> simp [es,eq_comm] <;> ring
  let K := fun u v : Cube m => (2:ℝ)^m *(nz (addMask m u v)+a (flip m (addMask m u v)))
  have posK (v) : 0≤form K v := by
    have eqK (u t) : K u t = ∑ x, h x * ch m u x * ch m t x := by
      dsimp only [K]; rw [←spec]; simp_rw [ch_add]; apply sum_congr rfl; intro x _; ring
    simp_rw [show K=(fun u v => ∑ x, h x * ch m u x * ch m v x) from by funext u v;exact eqK u v]
    exact spectral_psd h hp (fun x t => ch m t x) _
  have main := C04Signed.physical C work K posK
  let n : ℝ := (2:ℝ)^m
  have npos : 0<n := by dsimp [n]; positivity
  have sumrow (u : Cube m) : (∑ v, K u v)= n*(e+1) := by
    change (∑ v, n*(nz (addMask m u v)+a (flip m (addMask m u v))))=_
    rw [←mul_sum,sum_add m u (fun s => nz s+a (flip m s)),sum_add_distrib,sum_flip,at0]
    simp [nz]
  have lhs : form K (fun _ => 1) = n*n*(e+1) := by
    simp [form,sumrow,cube_card,n]; ring
  let tail := (2:ℝ)^(2*k)/2^m
  have cb (s : Cube m) : |nz s + a (flip m s)| * min 1 ((2:ℝ)^(2*k)/2^(active m s)) ≤
      nz s+tail*(2^(active m (flip m s))*|a (flip m s)|) := by
    have fac : (2:ℝ)^(2*k)/2^(active m s) = tail*2^(active m (flip m s)) := by
      dsimp [tail]
      have eqp : (2:ℝ)^m=(2:ℝ)^(active m s)*2^(active m (flip m s)) := by rw [←pow_add,flipwt]
      rw [eqp]
      field_simp; ring
    by_cases zs : s=origin m
    · have z0 : active m s = 0 := by rw [zs,active_origin]
      have af : a (flip m s)=0 := band _ (by have := flipwt m s; omega)
      rw [af]; simp only [nz,if_pos zs,add_zero,abs_of_nonneg he,abs_zero,mul_zero]
      exact mul_le_of_le_one_right he (min_le_left _ _)
    · simp only [nz,if_neg zs,zero_add]
      calc
        _ ≤ |a (flip m s)| *((2:ℝ)^(2*k)/2^(active m s)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
        _ = _ := by rw [fac]; ring
  have upper (u : Cube m) : (∑ v, |K u v| *cap m k u v) ≤
      n*(e+tail*∑ t, 2^(active m t)*|a t|) := by
    have ee (v) : |K u v| *cap m k u v = n*(|nz (addMask m u v)+a (flip m (addMask m u v))| *
        min 1 ((2:ℝ)^(2*k)/2^(active m (addMask m u v)))) := by
      dsimp only [K,cap]; rw [abs_mul,abs_of_pos npos,mul_assoc]
    simp_rw [ee]
    rw [←mul_sum,sum_add m u (fun s => |nz s+a (flip m s)| *min 1 ((2:ℝ)^(2*k)/2^(active m s)))]
    apply mul_le_mul_of_nonneg_left _ npos.le
    calc
      _ ≤ ∑ s, (nz s+tail*(2^(active m (flip m s))*|a (flip m s)|)) := sum_le_sum (fun s _ => cb s)
      _ = _ := by rw [sum_add_distrib,←mul_sum,sum_flip m (fun t => 2^(active m t)*|a t|)]; simp [nz]
  have hi := main.trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun u _ => upper u)) (by positivity))
  rw [lhs] at hi
  simp only [sum_const,card_univ,nsmul_eq_mul,cube_card,Nat.cast_pow,Nat.cast_ofNat] at hi
  apply (mul_le_mul_iff_of_pos_left (mul_pos npos npos)).mp
  convert hi using 1 <;> dsimp only [tail,n] <;> ring

#print axioms operational
end C04Walsh
