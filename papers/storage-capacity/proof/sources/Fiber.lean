import Lift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace C04Fiber
open C01 C01Lift Finset
open scoped BigOperators

instance cf : (n : Nat) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := cf n; inferInstanceAs (Fintype (Bool × Cube n))

theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Bool × Cube n) = _
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ,Nat.mul_comm]

theorem total_sum {n} (f : Cube n → ℤ) : total n f = ∑ x, f x := by
  induction n with
  | zero => simp [total,Cube]
  | succ n ih =>
    change total n _ + total n _ = ∑ x : Bool × Cube n, f x
    rw [Fintype.sum_prod_type]
    simp [ih,Fintype.sum_bool,add_comm]

def enc {X : Type} : (C : List (Wire X)) → X → Cube C.length
  | [], _ => ()
  | p::C,x => (p x,enc C x)

theorem af_const (n : Nat) (b : Bool) : Aff n (fun _ => b) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨false,_,ih,by simp⟩

theorem parity_constant {X} (C : List (Wire X)) (v z : Cube C.length) :
    ∃ b : Bool, ∀ x, enc C x = z → cacheParity C v x = b := by
  induction C with
  | nil => exact ⟨false,by intros; rfl⟩
  | cons c cs ih =>
    obtain ⟨v,vs⟩ := v; obtain ⟨z,zs⟩ := z
    obtain ⟨b,hb⟩ := ih vs zs
    refine ⟨if v then b ^^ z else b,?_⟩
    intro x hx
    change (c x, enc cs x) = (z,zs) at hx
    rcases Prod.mk.inj hx with ⟨h1,h2⟩
    cases v <;> simp [cacheParity,bx,hb x h2,h1,Bool.xor_comm]

/-- Specializing every retained wire is valid on any fiber of the actual encoder. -/
theorem specialize {n k : Nat} (C : List (Wire (Cube n))) (z : Cube C.length)
    {f} (on : Can (withCache (Aff n) C) k f) :
    ∃ g, Can (Aff n) k g ∧ ∀ x, enc C x = z → g x = f x := by
  let X := {x : Cube n // enc C x = z}
  let π : X → Cube n := Subtype.val
  let S := fun h : Wire X => ∃ g, Aff n g ∧ pull π g = h
  have base (u) (hu : withCache (Aff n) C u) : S (pull π u) := by
    obtain ⟨a,t,ha,rfl⟩ := (span_iff _ _ _).mp hu
    obtain ⟨b,hb⟩ := parity_constant C t z
    refine ⟨bx a (fun _ => b),(affClosed _).xor ha (af_const n b),?_⟩
    funext x
    exact congrArg (fun j => a x.val ^^ j) (hb x.val x.property).symm
  obtain ⟨T,rr,hT⟩ := canPull on π base
  obtain ⟨V,rv,liftOut⟩ := runLift rr π (U:=Aff n) (fun _ hu => hu)
  obtain ⟨g,hg,eq⟩ := liftOut _ hT
  exact ⟨g,⟨_,rv,hg⟩,fun x hx => congrFun eq (⟨x,hx⟩ : X)⟩

def signR (b : Bool) : ℝ := (sgn b : ℝ)

theorem signprod (b c : Bool) : signR (b ^^ c) = signR b * signR c := by
  simp only [signR,sgnXor,Int.cast_mul]

theorem signs_sum {n} (f : Wire (Cube n)) :
    ∑ x, signR (f x) = (bias f : ℝ) := by
  simp only [signR,bias,total_sum,Int.cast_sum]

theorem signs_cap {n} (f : Wire (Cube n)) :
    (∑ x, signR (f x)) ≤ (2:ℝ)^n := by
  calc
    _ ≤ ∑ _x : Cube n, (1:ℝ) := by
      apply sum_le_sum; intro x _; cases e : f x <;> norm_num [signR,sgn]
    _ = _ := by simp [cube_card]

theorem raw_pair {m k l} (u v : Cube m) {g h}
    (cg : Can (Aff (pairN m)) k g) (ch : Can (Aff (pairN m)) l h) :
    (2:ℝ)^(active m (addMask m u v)) *
      (∑ x, signR (bx (pairQ m u) g x) * signR (bx (pairQ m v) h x)) ≤
      (2:ℝ)^(pairN m) * 2^(k+l) := by
  let s := addMask m u v
  let f := bx (pairQ m s) (bx g h)
  have comb := canXor (affClosed _) cg ch
  obtain ⟨T,rr,out⟩ := comb
  obtain ⟨a,ha,hb⟩ := run_witness (affClosed _) rr (pairQ m s) out
  have ub := mul_le_mul_of_nonneg_left (pairFourier m s a ha) (by positivity : (0:ℤ) ≤ 2^(k+l))
  have ie : (2:ℤ)^(active m s) * bias f ≤ 2^(pairN m) * 2^(k+l) := by
    have hi := mul_le_mul_of_nonneg_left ((le_abs_self (bias f)).trans (hb.trans ub)) (by positivity : (0:ℤ) ≤ 2^(active m s))
    calc
      _ ≤ _ := hi
      _ = ((2:ℤ)^(gap m s)*2^(active m s))*2^(k+l) := by ring
      _ = _ := by rw [←pow_add,pairCount]
  have eqn : bx (bx (pairQ m u) g) (bx (pairQ m v) h) = f := by rw [exchange,pair_xor]
  simp_rw [←signprod]
  change _ * (∑ x, signR (bx (bx (pairQ m u) g) (bx (pairQ m v) h) x)) ≤ _
  rw [eqn,signs_sum]
  exact_mod_cast ie

theorem interpolate {N V : ℝ} {d l : Nat} (hN : 0≤N) (hV : V≤N)
    (hr : 2^d * V ≤ N*2^l) (q : ℝ) (hq : 1/2≤q) (hu : q≤1) :
    q^l * V ≤ N*q^d := by
  have pos : 0<q := by linarith
  rcases le_total d l with h|h
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : q^a ≤ 1 := pow_le_one₀ pos.le hu
    rw [pow_add]; calc
      _ ≤ (q^d*q^a)*N := mul_le_mul_of_nonneg_left hV (by positivity)
      _ ≤ N*q^d := by nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hN (pow_nonneg pos.le d))]
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add] at hr ⊢
    have h1 : (2:ℝ)^a*V ≤ N := by
      apply (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ)<2^l)).mp
      nlinarith only [hr]
    have h2 : (1/2:ℝ)^a ≤ q^a := pow_le_pow_left₀ (by norm_num) hq a
    have hh : V ≤ N*(1/2:ℝ)^a := by
      rw [div_pow,one_pow,mul_one_div]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [h1,mul_comm V ((2:ℝ)^a)]
    have hh' := (hh.trans (mul_le_mul_of_nonneg_left h2 hN))
    nlinarith only [mul_le_mul_of_nonneg_left hh' (pow_nonneg pos.le l)]

theorem row (m : Nat) (u : Cube m) (q : ℝ) :
    ∑ v : Cube m, q^(active m (addMask m u v)) = (1+q)^m := by
  induction m with
  | zero => simp [Cube,active,addMask]
  | succ m ih =>
    obtain ⟨a,u⟩ := u
    change ∑ v : Bool × Cube m, _ = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases a <;> simp [addMask,active,pow_succ,Finset.sum_mul,Finset.mul_sum,
      ←Finset.sum_mul,ih] <;> ring_nf <;> rw [←Finset.mul_sum,ih]


theorem phase_pair_cap {m} (u v : Cube m) (g h : Wire (Cube (pairN m))) :
    (∑ x, signR (bx (pairQ m u) g x)*signR (bx (pairQ m v) h x)) ≤
    (2:ℝ)^(pairN m) := by
  simp_rw [←signprod]
  exact signs_cap (bx (bx (pairQ m u) g) (bx (pairQ m v) h))

/-- Capped pairwise joint correctness on a genuine single physical cache fiber.
    Uniform averaging across queries gives a geometric dual at every q in [1/2,1]. -/
theorem physical {m k : Nat} (C : List (Wire (Cube (pairN m))))
    (on : ∀ u, Budget (withCache (Aff _) C) k (pairQ m u))
    (q : ℝ) (hq : 1/2≤q) (hu : q≤1) :
    (2:ℝ)^m * q^(2*k) ≤ 2^C.length * (1+q)^m := by
  classical
  have hq0 : 0<q := by linarith
  choose gates le ofn using on
  have specs : ∀ (z : Cube C.length) (u : Cube m),
    ∃ g, Can (Aff (pairN m)) (gates u) g ∧
      ∀ x, enc C x = z → g x = pairQ m u x :=
    fun z u => specialize C z (ofn u)
  choose g hg gw using specs
  let phase := fun z u x => signR (bx (pairQ m u) (g z u) x)
  let score := fun z x => ∑ u : Cube m, phase z u x
  have point (x) : ((2:ℝ)^m)^2 ≤ ∑ z : Cube C.length, (score z x)^2 := by
    have good (u : Cube m) : phase (enc C x) u x = 1 := by
      simp [phase,bx,gw (enc C x) u x rfl,signR,sgn]
    calc
      _ = (score (enc C x) x)^2 := by simp [score,good,cube_card]
      _ ≤ _ := Finset.single_le_sum (f:=fun z => (score z x)^2)
        (fun z _ => sq_nonneg _) (Finset.mem_univ (enc C x))
  have pair (z : Cube C.length) (u v : Cube m) :
      q^(2*k) * (∑ x, phase z u x*phase z v x) ≤
      2^(pairN m) * q^(active m (addMask m u v)) := by
    apply interpolate (by positivity) (phase_pair_cap u v _ _) _ q hq hu
    apply (raw_pair u v (hg z u) (hg z v)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    have := le u; have := le v; omega
  have block (z : Cube C.length) :
      q^(2*k) * (∑ x, (score z x)^2) ≤ (2:ℝ)^m *
        ((2:ℝ)^(pairN m)*(1+q)^m) := by
    calc
      _ = ∑ u : Cube m, ∑ v : Cube m, q^(2*k)*(∑ x,phase z u x*phase z v x) := by
        simp only [score,pow_two,sum_mul,mul_sum]
        rw [sum_comm]; apply sum_congr rfl; intro u _; rw [sum_comm]; apply sum_congr rfl; intro v _; apply sum_congr rfl; intro x _; ring
      _ ≤ ∑ u : Cube m, ∑ v : Cube m, (2:ℝ)^(pairN m)*q^(active m (addMask m u v)) :=
        sum_le_sum (fun u _ => sum_le_sum (fun v _ => pair z u v))
      _ = _ := by simp [←mul_sum,row,cube_card]
  have full : (2:ℝ)^(pairN m) * ((2:ℝ)^m)^2 * q^(2*k) ≤
      2^C.length * ((2:ℝ)^m * ((2:ℝ)^(pairN m)*(1+q)^m)) := by
    calc
      _ = q^(2*k)*(∑ _x : Cube (pairN m), ((2:ℝ)^m)^2) := by simp [cube_card];ring
      _ ≤ q^(2*k)*(∑ x : Cube (pairN m), ∑ z : Cube C.length, (score z x)^2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => point x)) (by positivity)
      _ = ∑ z : Cube C.length, q^(2*k)*(∑ x, (score z x)^2) := by rw [sum_comm,mul_sum]
      _ ≤ ∑ _z : Cube C.length, (2:ℝ)^m*((2:ℝ)^(pairN m)*(1+q)^m) :=
        sum_le_sum (fun z _ => block z)
      _ = _ := by simp [cube_card]
  apply (mul_le_mul_iff_of_pos_left (show 0 < (2:ℝ)^(pairN m)*2^m by positivity)).mp
  convert full using 1 <;> ring

#print axioms physical
#print axioms specialize
#print axioms raw_pair
end C04Fiber
