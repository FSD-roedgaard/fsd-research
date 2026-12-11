import Periods
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace C05Count
open C01 C01Lift C04Fiber C04Signed C04Walsh Finset
open scoped BigOperators Classical
noncomputable section

def bit (P : Prop) : ℝ := if P then 1 else 0
theorem b0 (P : Prop) : 0 ≤ bit P := by simp [bit]; split <;> norm_num
theorem b1 (P : Prop) : bit P ≤ 1 := by simp [bit]; split <;> norm_num
theorem band (P Q : Prop) : bit (P∧Q)=bit P*bit Q := by by_cases p:P <;> simp [bit,p]

theorem join_sq {X V : Type} [Fintype X] [Fintype V] (f : X→V) :
    (Fintype.card X:ℝ)^2 ≤ (Fintype.card V:ℝ)*∑ x,∑ y,bit (f x=f y) := by
  classical
  let cnt := fun v:V => ∑ x,bit (f x=v)
  have s1 : (∑ v,cnt v)=(Fintype.card X:ℝ) := by
    dsimp [cnt];rw [sum_comm];simp [bit]
  have s2 : (∑ v,(cnt v)^2)=∑ x,∑ y,bit (f x=f y) := by
    have single (a b : V) : (∑ v,bit (a=v)*bit (b=v))=bit (a=b) := by
      simp [bit,ite_mul,eq_comm]
    dsimp [cnt]
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm]; apply sum_congr rfl;intro x _;rw [sum_comm]
    simp_rw [single]
  have h:=sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℝ)) cnt
  simpa [s1,s2] using h

theorem symch (m) (a b:Cube m) : ch m a b=ch m b a := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨a,u⟩:=a;obtain ⟨b,v⟩:=b; simp [ch,ih u v,Bool.and_comm]

theorem signsq (m) (c v : Cube m) : (ch m c v)^2=1 := by
  rcases ch_sign m c v with h|h <;> rw [h] <;> norm_num

def dmap : (m:ℕ) → Cube (pairN m) → Cube (pairN m) → Cube m
  | 0,_,_=>()
  | m+1,(u,v,h),(a,b,x) => ((a&&b) ^^ ((u^^a)&&(v^^b)),dmap m h x)

theorem target_char (m) (c:Cube m) (h x:Cube (pairN m)) :
    signR (pairQ m c x ^^ pairQ m c (addMask _ h x))=ch m c (dmap m h x) := by
  induction m with
  | zero => simp [pairQ,ch,signR,sgn]
  | succ m ih =>
    obtain ⟨c,t⟩:=c;obtain ⟨u,v,h⟩:=h;obtain ⟨a,b,x⟩:=x
    simp only [pairN,addMask,pairQ,dmap,ch]
    rw [←ih]
    generalize pairQ m t x = i
    generalize pairQ m t (addMask (pairN m) h x) = j
    cases c <;> cases u <;> cases v <;> cases a <;> cases b <;> cases i <;> cases j <;> norm_num [signR,sgn]

def mult : (m:ℕ) → Cube (pairN m) → ℝ
 | 0,_ => 1
 | m+1,(a,b,h) => (if a || b then 2 else 4)*mult m h

theorem multiplicity (m) (h x : Cube (pairN m)) :
    (∑ y, bit (dmap m h y=dmap m h x))=mult m h := by
  induction m with
  | zero => simp [pairN,Cube,dmap,mult,bit]
  | succ m ih =>
    obtain ⟨a,b,h⟩:=h;obtain ⟨i,j,x⟩:=x
    change (∑ y : Bool × Bool × Cube (pairN m), _) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have eq (u v : Bool) (s t:Cube m) :
        bit (((u,s) : Cube (m+1))=(v,t))=bit (u=v)*bit (s=t) := by change bit (((u,s):Bool×Cube m)=(v,t))=_;rw [Prod.mk.injEq,band]
    simp only [dmap,eq,mult]
    have H:=ih h x
    simp [bit] at H
    cases a <;> cases b <;> cases i <;> cases j <;> simp [bit,Bool.xor_comm] <;> linarith

theorem mult_sum (m) : ∑ h,mult m h = (10:ℝ)^m := by
  induction m with
  | zero => simp [pairN,Cube,mult]
  | succ m ih =>
    change (∑ h : Bool × Bool × Cube (pairN m), _) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp [mult,←mul_sum,ih,pow_succ];ring

/-- An incidence bound for any subset of inputs and mask characters constant on it. -/
theorem general_incidence {X : Type} [Fintype X] (m : ℕ) (d : X → Cube m) (M : ℝ)
    (hM : 0≤M) (cap : ∀ x, (∑ y,bit (d y=d x))≤M)
    (D : X→ Prop) (E : Cube m→Prop) (s : Cube m→ℝ)
    (hs : ∀ c,(s c)^2=1) (agree:∀ c,E c → ∀ x,D x → ch m c (d x)=s c) :
    (∑ x,bit (D x))*(∑ c,bit (E c))≤(2:ℝ)^m * M := by
  classical
  let n:=∑ x,bit (D x)
  let v:= fun c:Cube m => ∑ x,bit (D x)*ch m c (d x)
  have point (c : Cube m) : bit (E c)*n^2 ≤ (v c)^2 := by
    by_cases e:E c
    · have w x : bit (D x)*ch m c (d x)=bit (D x)*s c := by
        by_cases d:D x <;> simp [bit,d,agree c e x]
      have vw : v c=n*s c := by simp only [v,w,←sum_mul,n]
      rw [vw,mul_pow,hs];simp [bit,e]
    · simp [bit,e,sq_nonneg]
  have ort (x y : X) :
    (∑ c,ch m c (d x)*ch m c (d y))=
    (2:ℝ)^m*bit (d x=d y) := by
    simp_rw [symch m _ (d x),symch m _ (d y)]
    rw [ortho];simp [bit,mul_ite]
  have energy : (∑ c,(v c)^2) ≤ (2:ℝ)^m*n*M := by
    have sw : (∑ c,(v c)^2) = ∑ x,∑ y,bit (D x)*bit (D y)*
        ((2:ℝ)^m*bit (d x=d y)) := by
      simp only [v,pow_two,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl;intro x _;rw [sum_comm];apply sum_congr rfl;intro y _
      rw [←ort,mul_sum]; apply sum_congr rfl;intro c _;ring
    rw [sw]
    calc
      _ ≤ ∑ x, ∑ y, ((2:ℝ)^m*bit (D x))*bit (d y=d x) := by
        apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
        by_cases a:D x <;> by_cases b:D y <;> by_cases d:d x=d y <;> simp [bit,a,b,d,eq_comm]
      _ ≤ ∑ x,((2:ℝ)^m*bit (D x))*M := by
        apply sum_le_sum;intro x _;rw [←mul_sum];apply mul_le_mul_of_nonneg_left (cap x)
        exact mul_nonneg (by positivity) (b0 _)
      _ = _ := by simp [←mul_sum,←sum_mul,n]
  have all:= (sum_le_sum fun c (_:c∈univ) => point c).trans energy
  rw [←sum_mul] at all
  have n0 : 0≤n:=sum_nonneg fun x _ => b0 _
  by_cases z:n=0
  · change n*_≤_;rw [z,zero_mul]; exact mul_nonneg (by positivity) hM
  · apply (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne n0 (Ne.symm z))).mp
    change n*_*n≤_*_;convert all using 1 <;> ring

/-- An incidence bound for any subset of inputs and mask characters constant on it. -/
theorem incidence (m) (h : Cube (pairN m))
    (D : Cube (pairN m)→ Prop) (E : Cube m→Prop) (s : Cube m→ℝ)
    (hs : ∀ c,(s c)^2=1) (agree:∀ c,E c → ∀ x,D x → ch m c (dmap m h x)=s c) :
    (∑ x,bit (D x))*(∑ c,bit (E c))≤(2:ℝ)^m * mult m h := by
  apply general_incidence m (dmap m h) (mult m h) _ (fun x => (multiplicity m h x).le) D E s hs agree
  rw [←multiplicity m h (origin _)];exact sum_nonneg fun _ _ => b0 _

#print axioms incidence
end
end C05Count
