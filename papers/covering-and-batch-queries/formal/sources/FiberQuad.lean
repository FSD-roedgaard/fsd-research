import SixQuadratic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! A common cache fiber and quadratic residual cosets. -/
namespace C04FiberQuad
open C01 C01Lift C02Quadratic

theorem rank_budget {n} (g : Wire (Cube n)) (hq : Quadratic n g) (hz : bias g ≠ 0) :
    ∃ r, Can (Aff n) r g ∧ (2:Int)^r * |bias g| ≤ 2^n := by
  by_cases ha : Aff n g
  · exact ⟨0,(zero_can _ _).2 ha,by simpa using bias_bound n g⟩
  obtain ⟨a,b,la,lb,hd⟩ := peel hq ha
  have hn : bias (bx g (ba a b)) ≠ 0 := by rw [hd]; omega
  have hpos : 0 < (bias g).natAbs := Int.natAbs_pos.mpr hz
  have lim := bias_bound n (bx g (ba a b))
  have dbl : (bias (bx g (ba a b))).natAbs = 2*(bias g).natAbs := by rw [hd,Int.natAbs_mul]; rfl
  have inc : (bias (bx g (ba a b))).natAbs ≤ 2^n := by
    exact_mod_cast (show ((bias (bx g (ba a b))).natAbs:Int) ≤ 2^n by simpa [Int.natCast_natAbs] using lim)
  obtain ⟨j,run,bound⟩ := rank_budget (bx g (ba a b)) (quad_xor hq (quad_product la lb)) hn
  have rr := canXor (affClosed _) run (one_product la lb)
  rw [bx_assoc,bx_self,bx_comm,bx_zero] at rr
  refine ⟨j+1,rr,?_⟩
  rw [hd,abs_mul] at bound
  rw [pow_succ,mul_assoc]; simpa using bound
termination_by 2^n - (bias g).natAbs
decreasing_by omega

theorem total_mono {n} {u v : Cube n → Int} (h : ∀x, u x ≤ v x) : total n u ≤ total n v := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact add_le_add (ih (fun x => h (false,x))) (ih (fun x => h (true,x)))

theorem total_const (n) (a : Int) : total n (fun _ => a) = 2^n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,pow_succ]; ring

theorem total_swap (i j) (h : Cube i → Cube j → Int) :
    total i (fun x => total j (h x)) = total j (fun y => total i (fun x => h x y)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change total i _ + total i _ = total j (fun y => total i _ + total i _)
    rw [total_add, ih (fun x y => h (false,x) y), ih (fun x y => h (true,x) y)]

theorem hamming_le (m) (c d : Cube m) : hamming m c d ≤ m := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨a,c⟩ := c; obtain ⟨b,d⟩ := d; have h := ih c d
                 cases a <;> cases b <;> simp [hamming] <;> omega

def kernel (m k : Nat) (c d : Cube m) : Int := 2^(m-(hamming m c d-k))

theorem centered (m k : Nat) (d : Cube m) :
    total m (fun c => kernel m k c d) = total m (fun c => kernel m k c (origin m)) := by
  have aux (f : Nat → Int) : ∀ m, ∀ d : Cube m,
       total m (fun c => f (hamming m c d)) = total m (fun c => f (hamming m c (origin m))) := by
    intro j
    induction j generalizing f with
    | zero => intro d; cases d; rfl
    | succ j ih =>
      rintro ⟨a,d⟩
      have h0 := ih f d
      have h1 := ih (fun t => f (1+t)) d
      cases a <;> simp [total,hamming,origin] at * <;> omega
  exact aux (fun t => 2^(m-(t-k))) m d

theorem center_cost {m k} (u : Wire (Cube (pairN m))) :
    ∃ d : Cube m, ∀ c (f : Wire (Cube (pairN m))),
    Budget (Aff _) k f → Quadratic _ (bx (bx u (pairQ m c)) f) →
    (2:Int)^m * |bias (bx (bx u (pairQ m c)) f)| ≤ 2^(pairN m)*kernel m k c d := by
  obtain ⟨d,hd⟩ := dominatedPair u
  refine ⟨d,?_⟩
  rintro c f ⟨j,hj,hf⟩ hq
  let g := bx (bx u (pairQ m c)) f
  change (2:Int)^m*|bias g| ≤ 2^(pairN m)*kernel m k c d
  by_cases z : bias g = 0
  · rw [z,abs_zero,mul_zero]; unfold kernel; positivity
  obtain ⟨r,rg,bound⟩ := rank_budget g hq z
  have joint := canXor (affClosed _) rg hf
  change Can _ _ (bx (bx (bx u (pairQ m c)) f) f) at joint
  rw [bx_assoc,bx_self,bx_comm,bx_zero] at joint
  have dist := hd c _ joint
  have hdist := hamming_le m c d
  let e := hamming m c d-k
  have her : e ≤ r := by dsimp [e]; omega
  have hem : e ≤ m := by dsimp [e]; omega
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:Int) ≤ 2) her) (abs_nonneg (bias g))
  have q := mul_le_mul_of_nonneg_left (p.trans bound) (show 0 ≤ (2:Int)^(m-e) by positivity)
  have hm : m-e+e=m := by omega
  rw [←mul_assoc,←pow_add,hm] at q
  simpa [kernel,e,mul_comm] using q

#print axioms rank_budget
#print axioms center_cost
end C04FiberQuad

namespace C04FiberQuad
open C01 C01Lift C02Quadratic

def bit (a : Bool) : Int := if a then 1 else 0
def size {n} (A : Wire (Cube n)) := total n (fun x => bit (A x))

def enumCube : (n : Nat) → List (Cube n)
  | 0 => [()]
  | n+1 => (enumCube n).map (fun x => (false,x)) ++ (enumCube n).map (fun x => (true,x))

theorem mem_enum (n) (x : Cube n) : x ∈ enumCube n := by
  induction n with
  | zero => cases x; simp [enumCube]
  | succ n ih => obtain ⟨a,x⟩ := x; cases a <;> simp [enumCube, ih]

theorem ortho {X} (ps : List (Wire X)) (x : X) (b : Bool) :
    total ps.length (fun t => sgn (cacheParity ps t x ^^ b)) =
       if (∀ p ∈ ps, p x = false) then (2:Int)^ps.length * sgn b else 0 := by
  classical
  induction ps generalizing b with
  | nil => simp [cacheParity,total,zero]
  | cons p ps ih =>
    have eqn (t : Cube ps.length) :
        (bx (cacheParity ps t) p x ^^ b) = (cacheParity ps t x ^^ (p x ^^ b)) := by simp [bx,Bool.xor_assoc]
    change total ps.length (fun t => sgn (cacheParity ps t x ^^ b)) +
      total ps.length (fun t => sgn (bx (cacheParity ps t) p x ^^ b)) = _
    simp only [eqn,ih,List.forall_mem_cons,List.length_cons]
    by_cases h : ∀ a∈ps, a x=false
    · simp only [if_pos h]
      cases e : p x <;> cases b <;> simp [pow_succ,sgn,if_pos h] <;> ring
    · simp only [h, if_false, and_false, add_zero]

theorem quad_parity {n} (ps : List (Wire (Cube n))) (h : ∀p∈ps, Quadratic n p)
    (t : Cube ps.length) : Quadratic n (cacheParity ps t) := by
  induction ps with
  | nil => exact quad_aff (affClosed _).nil
  | cons f ps ih =>
    obtain ⟨a,t⟩ := t
    have hh := ih (fun p hp => h p (by simp [hp])) t
    cases a
    · exact hh
    · exact quad_xor hh (h f (by simp))

theorem fiber_lower {n} (ps : List (Wire (Cube n))) (A g : Wire (Cube n)) (hg : g ∈ ps)
    (hz : ∀x, A x=true → ∀p∈ps, p x=false) :
    (2:Int)^ps.length * size A ≤ total ps.length (fun t => bias (bx (cacheParity ps t) g)) := by
  classical
  unfold bias
  rw [total_swap]
  change (2:Int)^ps.length * total n (fun x => bit (A x)) ≤ _
  rw [←total_smul]
  apply total_mono
  intro x
  change (2:Int)^ps.length * bit (A x) ≤ total ps.length (fun t => sgn (cacheParity ps t x ^^ g x))
  rw [ortho]
  by_cases h : ∀p∈ps, p x=false
  · rw [if_pos h,h g hg]; cases A x <;> simp [bit,sgn]
  · have hh : A x=false := by cases e : A x <;> simp_all
    simp [h,hh,bit]

/-- A single specialization coset on an arbitrary physical fiber, from actual
raw straight-line programs. The affine-free layer model below instantiates it. -/
theorem fiber_coset {m k} (A : Wire (Cube (pairN m))) (P : Wire (Cube m))
    (v : Wire (Cube (pairN m))) (f : Cube m → Wire (Cube (pairN m)))
    (raw : ∀c, P c=true → Budget (Aff _) k (f c))
    (q : ∀c, P c=true → Quadratic _ (bx (bx v (pairQ m c)) (f c)))
    (agree : ∀c, P c=true → ∀x, A x=true → bx (bx v (pairQ m c)) (f c) x=false) :
    (2:Int)^m * size P * size A ≤ 2^(pairN m)*total m (fun c => kernel m k c (origin m)) := by
  classical
  let h (c : Cube m) := if P c then bx (bx v (pairQ m c)) (f c) else zero
  let ps := (enumCube m).map h
  let w (t : Cube ps.length) := cacheParity ps t
  have he (c : Cube m) : h c ∈ ps := List.mem_map.mpr ⟨c,mem_enum m c,rfl⟩
  have hpq : ∀p∈ps, Quadratic _ p := by
    intro p hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    by_cases hh : P c=true
    · simpa [h,hh] using q c hh
    · simpa [h,hh] using quad_aff (affClosed (pairN m)).nil
  have hz : ∀x, A x=true → ∀g∈ps, g x=false := by
    intro x hx g hg
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hg
    by_cases hh : P c=true
    · simpa [h,hh] using agree c hh x hx
    · simp [h,hh,zero]
  let val (c : Cube m) (t : Cube ps.length) := (2:Int)^m * bit (P c) * bias (bx (w t) (h c))
  have lower (c : Cube m) :
      (2:Int)^ps.length * (2^m*size A) * bit (P c) ≤ total ps.length (val c) := by
    dsimp [val]
    rw [total_smul]
    cases hp : P c with
    | false => simp [bit]
    | true =>
      simp only [bit, ↓reduceIte, mul_one]
      have lo := fiber_lower ps A (h c) (he c) hz
      have mult := mul_le_mul_of_nonneg_left lo (show (0:Int) ≤ 2^m by positivity)
      simpa [w, mul_assoc,mul_left_comm,mul_comm] using mult
  have upper (t : Cube ps.length) :
      total m (fun c => val c t) ≤ 2^(pairN m)*total m (fun c => kernel m k c (origin m)) := by
    obtain ⟨d,hd⟩ := center_cost (k:=k) (bx (w t) v)
    rw [←centered m k d,←total_smul]
    apply total_mono
    intro c
    dsimp only [val]
    cases hh : P c with
    | false => simp only [bit, Bool.false_eq_true, ↓reduceIte,mul_zero,zero_mul]; unfold kernel; positivity
    | true =>
      have eqn : bx (bx (bx (w t) v) (pairQ m c)) (f c) = bx (w t) (h c) := by
        simp [h,hh,bx_assoc]
      have qq := quad_xor (quad_parity ps hpq t) (hpq _ (he c))
      have bound := hd c (f c) (raw c hh) (eqn ▸ qq)
      rw [eqn] at bound
      simp only [bit,↓reduceIte,mul_one]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans bound
  have a := total_mono lower
  rw [total_smul,total_swap] at a
  have b := total_mono upper
  rw [total_const] at b
  have comb := a.trans b
  have pos : (0:Int)<2^ps.length := by positivity
  apply le_of_mul_le_mul_left (a := (2:Int)^ps.length) _ pos
  simpa [size,mul_assoc,mul_left_comm,mul_comm] using comb

#print axioms fiber_coset
end C04FiberQuad

namespace C04FiberQuad
open C01 C02Quadratic

def eqC : (b : Nat) → Cube b → Cube b → Bool
  | 0,_,_ => true
  | b+1,(j,s),(i,t) => (j == i) && eqC b s t

theorem eqC_true (b : Nat) (s t : Cube b) : eqC b s t=true ↔ s=t := by
  induction b with
  | zero => cases s; cases t; simp [eqC]
  | succ b ih => obtain ⟨j,s⟩ := s; obtain ⟨i,t⟩ := t
                 simp only [eqC,Bool.and_eq_true,beq_iff_eq,ih]
                 constructor
                 · rintro ⟨rfl,rfl⟩; rfl
                 · rintro hh; cases hh; exact ⟨rfl,rfl⟩

theorem delta (b : Nat) (t : Cube b) : total b (fun s => bit (eqC b s t)) = 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    obtain ⟨i,t⟩ := t
    have hh := ih t
    have zz : total b (fun _ => (0:Int)) = 0 := by simp [total_const]
    cases i <;> simp [eqC,total,bit] at hh ⊢ <;> rw [hh,zz] <;> decide


theorem sum_fibers {n b} (store : Cube n → Cube b) :
    total b (fun s => size (fun x => eqC b s (store x))) = (2:Int)^n := by
  unfold size
  rw [total_swap]
  simp_rw [delta]
  simp [total_const]

/-- Full finite converse for arbitrary advice and a free table of raw circuits.
Each (public query, physical word) can select its own actual AND program. -/
theorem quadratic_lookup {m b k} (store : Cube (pairN m) → Cube b)
    (dec : Cube b → Cube m → Wire (Cube (pairN m)))
    (program : ∀s c, Budget (Aff _) k (dec s c))
    (qoutput : ∀s c, Quadratic _ (dec s c))
    (correct : ∀c x, dec (store x) c x = pairQ m c x) :
    (2:Int)^m*2^m ≤ 2^b * total m (fun c => kernel m k c (origin m)) := by
  let A (s : Cube b) := fun x => eqC b s (store x)
  have per (s : Cube b) :=
    fiber_coset (m:=m) (k:=k) (A s) (fun _ => true) zero (dec s)
      (fun c _ => program s c)
      (fun c _ => by rw [bx_zero]; exact quad_xor (C02SixQuadratic.pairQuadratic m c) (qoutput s c))
      (fun c _ x hx => by
        have hs := (eqC_true b s (store x)).1 hx
        rw [hs,bx_zero]; simp [bx, correct])
  have psize : size (n:=m) (fun _ => true) = (2:Int)^m := by simp [size,bit,total_const]
  simp only [psize] at per
  have allF := total_mono per
  rw [total_smul,total_const] at allF
  have hsum : total b (fun s => size (A s)) = (2:Int)^(pairN m) := sum_fibers store
  rw [hsum] at allF
  apply le_of_mul_le_mul_left (a:= (2:Int)^(pairN m)) _ (by positivity)
  simpa [mul_comm,mul_assoc,mul_left_comm] using allF

/-- Syntactic layer with affine readout, all products of initial affine forms
in parallel. Public masks and stored words may select different whole layers. -/
structure Layer (n : Nat) where
  readout : Wire (Cube n)
  affine_readout : Aff n readout
  gates : List (Wire (Cube n) × Wire (Cube n))
  affine_inputs : ∀g∈gates, Aff n g.1 ∧ Aff n g.2

def gateSum {n} : List (Wire (Cube n) × Wire (Cube n)) → Wire (Cube n)
  | [] => zero
  | (a,b)::l => bx (ba a b) (gateSum l)

def Layer.eval {n} (p : Layer n) := bx p.readout (gateSum p.gates)

theorem gateSum_real {n} (l : List (Wire (Cube n) × Wire (Cube n)))
    (h : ∀g∈l, Aff n g.1 ∧ Aff n g.2) :
    Can (Aff n) l.length (gateSum l) ∧ Quadratic n (gateSum l) := by
  induction l with
  | nil => exact ⟨canZero (affClosed _),quad_aff (affClosed _).nil⟩
  | cons pair l ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨r,q⟩ := ih (fun g hg => h g (by simp [hg]))
    obtain ⟨ha,hb⟩ := h (a,b) (by simp)
    refine ⟨?_,quad_xor (quad_product ha hb) q⟩
    simpa [Nat.add_comm] using canXor (affClosed _) (one_product ha hb) r

theorem Layer.real {n} (p : Layer n) :
    Can (Aff n) p.gates.length p.eval ∧ Quadratic n p.eval := by
  obtain ⟨r,q⟩ := gateSum_real p.gates p.affine_inputs
  refine ⟨?_,quad_xor (quad_aff p.affine_readout) q⟩
  simpa [Layer.eval] using canXor (affClosed _) ((zero_can _ _).2 p.affine_readout) r

theorem layer_lookup {m b k} (store : Cube (pairN m) → Cube b)
    (sel : Cube b → Cube m → Layer (pairN m)) (budget : ∀s c, (sel s c).gates.length ≤ k)
    (correct : ∀c x, (sel (store x) c).eval x = pairQ m c x) :
    (2:Int)^m*2^m ≤ 2^b * total m (fun c => kernel m k c (origin m)) :=
  quadratic_lookup store (fun s c => (sel s c).eval)
    (fun s c => ⟨_,budget s c,(sel s c).real.1⟩) (fun s c => (sel s c).real.2) correct

#print axioms quadratic_lookup
#print axioms layer_lookup
end C04FiberQuad

namespace C04FiberQuad
open C01 C02Quadratic

noncomputable def sumR : (n : Nat) → (Cube n → ℝ) → ℝ
  | 0,f => f ()
  | n+1,f => sumR n (fun x => f (false,x)) + sumR n (fun x => f (true,x))

theorem cast_total (n) (f : Cube n → Int) : (total n f : ℝ)=sumR n (fun x => (f x : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,sumR,Int.cast_add,ih]

theorem sumR_mono {n} {f g : Cube n → ℝ} (h : ∀x, f x≤g x) : sumR n f≤sumR n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact add_le_add (ih (fun x => h (false,x))) (ih (fun x => h (true,x)))

theorem sumR_mul (n) (a : ℝ) (f : Cube n → ℝ) : sumR n (fun x => a*f x)=a*sumR n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR,ih]; ring

def zeros : (m : Nat) → Cube m → Nat
  | 0,_ => 0
  | m+1,(false,t) => zeros m t+1
  | m+1,(true,t) => zeros m t

theorem zeros_dist (m) (c : Cube m) : zeros m c + hamming m c (origin m)=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨a,c⟩ := c
    cases a <;> simp [zeros,hamming,origin] <;> have := ih c <;> omega

theorem moment (m) (u : ℝ) : sumR m (fun c => u^zeros m c) = (1+u)^m := by
  induction m with
  | zero => simp [sumR,zeros]
  | succ m ih =>
    change sumR m (fun x => u^(zeros m x+1)) + sumR m (fun x => u^zeros m x) = _
    have h (x : Cube m) : u^(zeros m x+1)=u*u^(zeros m x) := by rw [pow_succ,mul_comm]
    simp_rw [h]; rw [sumR_mul,ih,pow_succ]; ring

theorem cap_point (m d k : Nat) (hd : d≤m) (u : ℝ) (h1 : 1≤u) (h2 : u≤2) :
    u^m * 2^(m-(d-k)) ≤ (2:ℝ)^m * u^k * u^(m-d) := by
  have hu : 0≤u := by linarith
  have splitm : m-d+d=m := by omega
  by_cases h : d≤k
  · have eu := pow_le_pow_right₀ h1 h
    have ey := mul_le_mul_of_nonneg_left eu (show (0:ℝ) ≤ u^(m-d) by positivity)
    rw [←pow_add,splitm] at ey
    have hh := mul_le_mul_of_nonneg_right ey (show (0:ℝ) ≤ 2^m by positivity)
    simpa [Nat.sub_eq_zero_of_le h,mul_comm,mul_left_comm,mul_assoc] using hh
  · let e:=d-k
    have hdk : k+e=d := by dsimp [e]; omega
    have hme : m-e+e=m := by dsimp [e]; omega
    have p : u^e ≤ (2:ℝ)^e := pow_le_pow_left₀ hu h2 e
    calc u^m * 2^(m-e)
         = (u^(m-d)*u^k*2^(m-e)) * u^e := by
             have hei : u^(m-d)*(u^k*u^e)=u^m := by rw [←pow_add,hdk,←pow_add,splitm]
             rw [←hei]; ring
       _ ≤ (u^(m-d)*u^k*2^(m-e)) * 2^e := mul_le_mul_of_nonneg_left p (by positivity)
       _ = 2^m*u^k*u^(m-d) := by
             have hei : (2:ℝ)^(m-e)*2^e=2^m := by rw [←pow_add,hme]
             rw [←hei]; ring

theorem kernel_moment (m k : Nat) (u : ℝ) (h1 : 1≤u) (h2 : u≤2) :
    u^m * (total m (fun c => kernel m k c (origin m)) : ℝ) ≤ 2^m*u^k*(1+u)^m := by
  rw [cast_total,←sumR_mul,←moment,←sumR_mul]
  apply sumR_mono
  intro c
  simp only [kernel,Int.cast_pow,Int.cast_ofNat]
  have hz := zeros_dist m c
  have e : zeros m c = m-hamming m c (origin m) := by omega
  rw [e]
  exact cap_point m _ k (hamming_le ..) u h1 h2

theorem quadratic_tradeoff {m b k} (store : Cube (pairN m) → Cube b)
    (dec : Cube b → Cube m → Wire (Cube (pairN m)))
    (program : ∀s c, Budget (Aff _) k (dec s c))
    (qoutput : ∀s c, Quadratic _ (dec s c))
    (correct : ∀c x, dec (store x) c x = pairQ m c x)
    (u : ℝ) (h1 : 1≤u) (h2 : u≤2) :
    (2:ℝ)^m*u^m ≤ 2^b*u^k*(1+u)^m := by
  have hb := quadratic_lookup store dec program qoutput correct
  have hb' : (2:ℝ)^m*2^m ≤ 2^b*(total m (fun c => kernel m k c (origin m)) : ℝ) := by exact_mod_cast hb
  have hu : 0≤u := by linarith
  have h := mul_le_mul_of_nonneg_right hb' (show (0:ℝ)≤u^m by positivity)
  have g := mul_le_mul_of_nonneg_left (kernel_moment m k u h1 h2) (show (0:ℝ)≤2^b by positivity)
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^m) _ (by positivity)
  calc (2:ℝ)^m * (2^m*u^m) ≤ 2^b * (u^m*(total m (fun c => kernel m k c (origin m)) : ℝ)) := by
         simpa only [mul_assoc,mul_comm,mul_left_comm] using h
       _ ≤ _ := by simpa only [mul_assoc,mul_comm,mul_left_comm] using g

#print axioms quadratic_tradeoff
end C04FiberQuad

namespace C04FiberQuad
open C01 C02Quadratic

/-- Exponentiated upper-interval binary-entropy converse at each finite size.
k/m lies in [1/3,1/2]. No rounding or asymptotic assumption. -/
theorem entropy_finite {m b k} (store : Cube (pairN m) → Cube b)
    (dec : Cube b → Cube m → Wire (Cube (pairN m)))
    (program : ∀s c, Budget (Aff _) k (dec s c))
    (qoutput : ∀s c, Quadratic _ (dec s c))
    (correct : ∀c x, dec (store x) c x = pairQ m c x)
    (hk : 0<k) (low : 2*k≤m) (high : m≤3*k) :
    (2:ℝ)^m * (k:ℝ)^k * ((m-k:Nat):ℝ)^(m-k) ≤ 2^b*(m:ℝ)^m := by
  let d := m-k
  have whole : d+k=m := by dsimp [d]; omega
  have d1 : k≤d := by dsimp [d]; omega
  have d2 : d≤2*k := by dsimp [d]; omega
  have pk : (0:ℝ)<k := by exact_mod_cast hk
  have pd : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have h1 : (1:ℝ)≤d/k := by apply (le_div_iff₀ pk).2; simpa using (show (k:ℝ)≤d by exact_mod_cast d1)
  have h2 : (d:ℝ)/k≤2 := by apply (div_le_iff₀ pk).2; exact_mod_cast d2
  have h := quadratic_tradeoff store dec program qoutput correct ((d:ℝ)/k) h1 h2
  have eqn : (1+(d:ℝ)/k)=(m:ℝ)/k := by
    apply (eq_div_iff (ne_of_gt pk)).2
    have v := (div_mul_cancel₀ (d:ℝ) (ne_of_gt pk))
    have w : (d:ℝ)+(k:ℝ)=m := by exact_mod_cast whole
    linarith only [v,w]
  rw [eqn,div_pow,div_pow,div_pow] at h
  have posk : 0<(k:ℝ)^k := by positivity
  have posm : 0<(k:ℝ)^m := by positivity
  have hmul := mul_le_mul_of_nonneg_right h (show (0:ℝ)≤(k:ℝ)^k*(k:ℝ)^m by positivity)
  have reduce : (2:ℝ)^m*(d:ℝ)^m*(k:ℝ)^k ≤ 2^b*(d:ℝ)^k*(m:ℝ)^m := by
    calc _ = ((2:ℝ)^m*((d:ℝ)^m/(k:ℝ)^m))*((k:ℝ)^k*(k:ℝ)^m) := by field_simp [ne_of_gt pk]; ring
         _ ≤ _ := hmul
         _ = _ := by field_simp [ne_of_gt pk]
  have expand : (d:ℝ)^m=(d:ℝ)^d*(d:ℝ)^k := by rw [←pow_add,whole]
  rw [expand] at reduce
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^k) _ (by positivity)
  simpa only [d,mul_comm,mul_assoc,mul_left_comm] using reduce

#print axioms entropy_finite
end C04FiberQuad

namespace C04FiberQuad
open C01 C02Quadratic

/-- A code below the finite capacity can be jointly correct only on a small
raw source set. The source may be any chosen subset, without independence. -/
theorem joint_strong_converse {m b k} (store : Cube (pairN m) → Cube b)
    (dec : Cube b → Cube m → Wire (Cube (pairN m))) (good : Wire (Cube (pairN m)))
    (program : ∀s c, Budget (Aff _) k (dec s c))
    (qoutput : ∀s c, Quadratic _ (dec s c))
    (correct : ∀x, good x=true → ∀c, dec (store x) c x=pairQ m c x) :
    (2:Int)^m*2^m*size good ≤ 2^b * (2^(pairN m)*total m (fun c => kernel m k c (origin m))) := by
  let A (s : Cube b) := fun x => good x && eqC b s (store x)
  have per (s : Cube b) :=
    fiber_coset (m:=m) (k:=k) (A s) (fun _ => true) zero (dec s)
      (fun c _ => program s c)
      (fun c _ => by rw [bx_zero]; exact quad_xor (C02SixQuadratic.pairQuadratic m c) (qoutput s c))
      (fun c _ x hx => by
        obtain ⟨hg,he⟩ := Bool.and_eq_true_iff.mp hx
        have hs := (eqC_true b s (store x)).1 he
        rw [hs,bx_zero]; simp [bx, correct x hg])
  have psize : size (n:=m) (fun _ => true) = (2:Int)^m := by simp [size,bit,total_const]
  simp only [psize] at per
  have fsum : total b (fun s => size (A s)) = size good := by
    unfold size
    rw [total_swap]
    apply total_congr
    intro x
    cases hg : good x
    · simp [A,hg,bit,total_const]
    · simpa [A,hg,bit] using delta b (store x)
  have total_bound := total_mono per
  rw [total_smul,total_const,fsum] at total_bound
  exact total_bound

#print axioms joint_strong_converse
end C04FiberQuad
