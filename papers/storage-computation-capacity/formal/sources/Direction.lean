import Counting
namespace C05Direction
open C01 C01Lift C04Fiber C04Signed C04Walsh C05Periods C05Count Finset
open scoped BigOperators Classical
noncomputable section

theorem add_commute (n) (x y:Cube n) : addMask n x y=addMask n y x := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨a,x⟩:=x;obtain ⟨b,y⟩:=y;simp [addMask,Bool.xor_comm,ih x y]

theorem collision {n} (C D : List (Wire (Cube n))) (aff:∀ u∈D,Aff n u) :
    ((2:ℝ)^n)^2 ≤ 2^C.length * 2^D.length * ∑ h,
      bit (Same D (origin n) h) * ∑ x,bit (Same C x (addMask n h x)) := by
  classical
  let f := fun x => (enc C x,enc D x)
  have h:=join_sq f
  have sw (x : Cube n) :
    (∑ y,bit (f x=f y))=∑ t, bit (Same D (origin n) t)*bit (Same C x (addMask n t x)) := by
    rw [←sum_add n x (fun y => bit (f x=f y))]
    apply sum_congr rfl;intro t _
    change bit (((enc C x,enc D x):Cube C.length × Cube D.length)=(enc C _,enc D _))=_
    rw [add_commute n x t,Prod.mk.injEq,←same_enc,←same_enc,band,same_shift aff];ring
  simp only [cube_card,Fintype.card_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sw] at h
  convert h using 2
  rw [sum_comm];simp only [mul_sum]

theorem pairN_eq (m) : pairN m=2*m := by induction m with
  | zero => rfl
  | succ m ih => simp [pairN,ih];omega

/-- Collision criterion for any differentiated Boolean output family. -/
theorem differentiated {n m} (C : List (Wire (Cube n))) (budget : Cube m → ℕ)
    (Q : Cube m → Wire (Cube n)) (d : Cube n → Cube n → Cube m) (M : Cube n → ℝ)
    (hM : ∀ h,0≤M h) (cap : ∀ h x,(∑ y,bit (d h y=d h x))≤M h)
    (characteristic : ∀ c h x,signR (Q c x ^^ Q c (addMask n h x))=ch m c (d h x))
    (work : ∀ c, Budget (withCache (Aff _) C) (budget c) (Q c)) :
    ((2:ℝ)^n)^2 * (∑ c,(1/(4:ℝ))^(budget c)) ≤ (2:ℝ)^C.length *
      (2^m*(∑ h,M h)) := by
  classical
  choose D len Ha a Haf Df using fun c => actual_periods C (work c)
  let ok := fun h c => Same (D c) (origin _) h
  let slab := fun (h x : Cube n) => Same C x (addMask _ h x)
  let vol := fun h => ∑ x,bit (slab h x)
  let q : ℝ := ((2:ℝ)^n)^2
  let w : Cube m→ℝ := fun c => (1/(4:ℝ))^(budget c)
  have lower (c : Cube m) : q*w c ≤ 2^C.length * ∑ h, bit (ok h c)*vol h := by
    let sumc := ∑ h, bit (ok h c)*vol h
    have sp : 0≤sumc := sum_nonneg fun _ _ => mul_nonneg (b0 _) (sum_nonneg fun _ _ => b0 _)
    have z : q ≤ 2^C.length * 2^(D c).length * sumc := collision C _ (Ha c)
    have zz : (2:ℝ)^(D c).length ≤ 4^(budget c) := by
      have v: (2:ℝ)^(2*budget c)=4^(budget c) := by rw [pow_mul];norm_num
      rw [←v];exact pow_le_pow_right₀ (by norm_num) (len c)
    have z2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zz (by positivity:(0:ℝ)≤2^C.length)) sp
    have hdiv : 0 < (4:ℝ)^(budget c) := by positivity
    change q*(1/(4:ℝ))^(budget c)≤2^C.length*sumc
    rw [one_div,inv_pow,←div_eq_mul_inv,div_le_iff₀ hdiv];nlinarith only [z.trans z2]
  have upper (h : Cube n) :
      vol h*(∑ c,bit (ok h c)) ≤ (2:ℝ)^m*M h := by
    apply general_incidence m (d h) (M h) (hM h) (cap h) (slab h) (ok h) (fun c => signR (a c (origin _) ^^ a c h))
    · intro c;cases a c (origin _) ^^ a c h <;> norm_num [signR,sgn]
    · intro c e x dx
      rw [←characteristic,Df c x (addMask _ h x) dx ((same_shift (Ha c) h x).mpr e),aff_delta (Haf c) h x]
  change q*(∑ c,w c) ≤ (2:ℝ)^C.length*(2^m*∑ h,M h)
  
  calc
      _ = ∑ c,q*w c := by rw [mul_sum]
      _ ≤ ∑ c,(2:ℝ)^C.length * ∑ h,bit (ok h c)*vol h := sum_le_sum fun c _ => lower c
      _ = (2:ℝ)^C.length* ∑ h,vol h*∑ c,bit (ok h c) := by
        rw [←mul_sum,sum_comm];congr 1;apply sum_congr rfl;intro h _;rw [←sum_mul,mul_comm]
      _ ≤ (2:ℝ)^C.length * ∑ h,(2:ℝ)^m*M h := mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => upper h) (by positivity)
      _ = _ := by rw [←mul_sum]

def dotQ : (m : ℕ) → Cube m → Cube m → Bool
 | 0,_,_ => false
 | m+1,(b,c),(a,x) => (b && a) ^^ dotQ m c x

theorem sign_dot (m) (c x : Cube m) : signR (dotQ m c x)=ch m c x := by
  induction m with
  | zero => simp [ch,dotQ,signR,sgn]
  | succ m ih =>
    obtain ⟨a,c⟩:=c;obtain ⟨b,x⟩:=x
    simp only [dotQ,signprod,ch];rw [ih];cases a <;> cases b <;> simp [signR,sgn]

/-- Every Boolean feature map, arbitrary joint physical preprocessing, arbitrary depth. -/
theorem universal {n t} (F : Cube n → Cube t) (M : Cube n → ℝ)
    (cap : ∀ h x,(∑ y,bit (addMask t (F y) (F (addMask n h y))=
      addMask t (F x) (F (addMask n h x)))) ≤ M h)
    (C : List (Wire (Cube n))) (budget : Cube t → ℕ)
    (work : ∀ c, Budget (withCache (Aff _) C) (budget c) (fun x => dotQ t c (F x))) :
    ((2:ℝ)^n)^2*(∑ c,(1/(4:ℝ))^(budget c)) ≤ (2:ℝ)^C.length *
      (2^t*(∑ h,M h)) := by
  classical
  apply differentiated C budget (fun c x => dotQ t c (F x))
    (fun h x => addMask t (F x) (F (addMask n h x))) M _ cap _ work
  · intro h;exact (sum_nonneg fun _ _ => b0 _).trans (cap h (origin n))
  · intro c h x;rw [signprod,sign_dot,sign_dot,symch t c (addMask ..),ch_add];rw [symch t c (F x),symch t c (F (addMask n h x))]

/-- Differential-uniformity storage lower bound, retaining its finite diagonal term. -/
theorem differential_uniformity {n t k : ℕ} (F : Cube n → Cube t) (Δ : ℝ)
    (cap : ∀ h, h ≠ origin n → ∀ x, (∑ y, bit (addMask t (F y) (F (addMask n h y))=
      addMask t (F x) (F (addMask n h x)))) ≤ Δ)
    (C : List (Wire (Cube n)))
    (work : ∀ c, Budget (withCache (Aff _) C) k (fun x => dotQ t c (F x))) :
    ((2:ℝ)^n)^2 ≤ 2^(C.length+2*k)*(2^n+((2:ℝ)^n-1)*Δ) := by
  classical
  let M (h:Cube n) := if h=origin n then (2:ℝ)^n else Δ
  have lim h x : (∑ y,bit (addMask t (F y) (F (addMask n h y))=
      addMask t (F x) (F (addMask n h x))))≤ M h := by
    by_cases e:h=origin n
    · simp only [M,if_pos e]
      calc
        _ ≤ ∑ _ : Cube n,(1:ℝ) := sum_le_sum fun _ _ => b1 _
        _ = _ := by simp [cube_card]
    · simpa [M,e] using cap h e x
  have raw := universal F M lim C (fun _=>k) work
  have Sm : (∑ h,M h)=(2:ℝ)^n+((2:ℝ)^n-1)*Δ := by
    have sep h : M h = (if h=origin n then (2:ℝ)^n-Δ else 0)+Δ := by
      by_cases e:h=origin n <;> simp [M,e]
    simp [sep,sum_add_distrib,cube_card];ring
  rw [Sm] at raw
  simp only [sum_const,card_univ,cube_card,Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul] at raw
  have vpos : (0:ℝ)<2^t := by positivity
  have h' : ((2:ℝ)^n)^2*(1/4:ℝ)^k ≤ 2^C.length*(2^n+((2:ℝ)^n-1)*Δ) := by
    apply (mul_le_mul_iff_of_pos_left vpos).mp;nlinarith only [raw]
  have zz : (2:ℝ)^(2*k)=4^k := by rw [pow_mul];norm_num
  rw [pow_add,zz]
  rw [one_div,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at h'
  linarith only [h',show 2^C.length*(2^n+((2:ℝ)^n-1)*Δ)*4^k=
    2^C.length*4^k*(2^n+((2:ℝ)^n-1)*Δ) by ring]

/-- Variable individual circuit budgets, common physical bank, unrestricted gate depth. -/
theorem physical {m} (C : List (Wire (Cube (pairN m)))) (budget : Cube m → ℕ)
    (work : ∀ c, Budget (withCache (Aff _) C) (budget c) (pairQ m c)) :
    (∑ c,(1/(4:ℝ))^(budget c)) ≤ (2:ℝ)^C.length * (5/4:ℝ)^m := by
  classical
  let q : ℝ := ((2:ℝ)^(pairN m))^2
  let w : Cube m→ℝ := fun c => (1/(4:ℝ))^(budget c)
  have nonneg (h:Cube (pairN m)) : 0≤mult m h := by
    rw [←multiplicity m h (origin _)];exact sum_nonneg fun _ _ => b0 _
  have lhs:=differentiated C budget (pairQ m) (dmap m) (mult m) nonneg
    (fun h x => (multiplicity m h x).le) (target_char m) work
  rw [mult_sum] at lhs
  have hq : q=16^m := by
    simp only [q,pairN_eq,←pow_mul];rw [show 2*m*2=4*m by omega,pow_mul];norm_num
  have qp : 0<q := by positivity
  apply (mul_le_mul_iff_of_pos_left qp).mp
  change q*(∑ c,w c)≤_
  convert lhs using 1
  rw [hq,←mul_assoc,mul_comm ((16:ℝ)^m) ((2:ℝ)^C.length),mul_assoc,←mul_pow,←mul_pow]; norm_num

#print axioms universal
#print axioms differential_uniformity
#print axioms differentiated
#print axioms physical
end
end C05Direction
