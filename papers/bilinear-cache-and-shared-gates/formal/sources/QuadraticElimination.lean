import FeatureElimination

/-! All Boolean quadratic caches, all scalar quadratic targets, all gate budgets.
    The degree predicate uses first differences; the spectral synthesis proof
    explicitly peels a product of two first differences of the current function. -/
namespace C02Quadratic
open C01 C01Lift C02Feature

def shift (n : Nat) := addMask n
def dif {n} (d : Cube n) (f : Wire (Cube n)) : Wire (Cube n) :=
  fun x => f x ^^ f (shift n x d)
def Quadratic (n : Nat) (f : Wire (Cube n)) : Prop := ∀ d, Aff n (dif d f)

theorem shift_zero (n) (x : Cube n) : shift n x (origin n) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    change (b ^^ false, shift n x (origin n)) = _
    simp only [ih,Bool.xor_false,Bool.false_xor]

theorem total_shift (n) (d : Cube n) (f : Cube n → Int) :
    total n (fun x => f (shift n x d)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,d⟩ := d
    cases b <;> simp only [total,shift,addMask,Bool.false_xor,Bool.true_xor,
      Bool.not_false,Bool.not_true] <;>
      change total n (fun x => f (_,shift n x d)) + total n (fun x => f (_,shift n x d)) = _ <;>
      rw [ih d (fun x => f (_,x)), ih d (fun x => f (_,x))]; omega

theorem aff_const (n) (b : Bool) : Aff n (fun _ => b) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨false,_,ih,by simp⟩

theorem diff_aff {n} {f : Wire (Cube n)} (hf : Aff n f) (d : Cube n) :
    ∃ b, ∀ x, dif d f x = b := by
  induction n with
  | zero => exact ⟨false,by intro x; cases x; cases d; simp [dif,shift,addMask]⟩
  | succ n ih =>
    obtain ⟨s,g,hg,he⟩ := hf
    obtain ⟨t,d⟩ := d
    obtain ⟨b,hb⟩ := ih hg d
    refine ⟨(s && t) ^^ b,?_⟩
    rintro ⟨u,x⟩
    have hx := hb x
    simp only [dif] at hx
    simp only [dif,shift,addMask,he]
    simp only [shift] at hx
    rw [← hx]
    cases u <;> cases t <;> cases s <;> cases g x <;> cases g (addMask n x d) <;> rfl

theorem aff_if_diffs_const {n} {f : Wire (Cube n)}
    (hc : ∀ d, ∃ b, ∀ x, dif d f x = b) : Aff n f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨s,hs⟩ := hc (true,origin n)
    let g := fun x : Cube n => f (false,x)
    have hg : Aff n g := by
      apply ih
      intro d
      obtain ⟨b,hb⟩ := hc (false,d)
      exact ⟨b,fun x => hb (false,x)⟩
    refine ⟨s,g,hg,?_⟩
    intro u x
    have hx := hs (false,x)
    change (f (false,x) ^^ f (true,shift n x (origin n))) = s at hx
    rw [shift_zero] at hx
    change f (u,x) = ((s && u) ^^ f (false,x))
    cases u <;> cases s <;> cases h : f (false,x) <;> cases j : f (true,x) <;> simp_all

theorem quad_aff {n} {f : Wire (Cube n)} (hf : Aff n f) : Quadratic n f := by
  intro d
  obtain ⟨b,hb⟩ := diff_aff hf d
  rw [show dif d f = fun _ => b from funext hb]
  exact aff_const n b

theorem quad_xor {n} {f g : Wire (Cube n)} (hf : Quadratic n f) (hg : Quadratic n g) :
    Quadratic n (bx f g) := by
  intro d
  have h : dif d (bx f g) = bx (dif d f) (dif d g) := by
    funext x; simp only [dif,bx]
    cases f x <;> cases g x <;> cases f (shift n x d) <;> cases g (shift n x d) <;> rfl
  rw [h]; exact (affClosed _).xor (hf d) (hg d)

theorem quad_product {n} {f g : Wire (Cube n)} (hf : Aff n f) (hg : Aff n g) :
    Quadratic n (ba f g) := by
  intro d
  obtain ⟨a,ha⟩ := diff_aff hf d
  obtain ⟨b,hb⟩ := diff_aff hg d
  let coeff (t : Bool) (w : Wire (Cube n)) := if t then w else zero
  have choose (t) (w) (h : Aff n w) : Aff n (coeff t w) := by
    cases t <;> simp [coeff,h,(affClosed _).nil]
  let result := bx (bx (coeff a g) (coeff b f)) (fun _ => a && b)
  have eqn : dif d (ba f g) = result := by
    funext x
    have h₁ := ha x
    have h₂ := hb x
    simp only [dif] at h₁ h₂
    simp only [dif,result,ba,bx,coeff,zero]
    cases a <;> cases b <;> cases h : f x <;> cases j : g x <;>
      cases p : f (shift n x d) <;> cases q : g (shift n x d) <;> simp_all [zero]
  rw [eqn]
  exact (affClosed _).xor ((affClosed _).xor (choose a g hg) (choose b f hf)) (aff_const ..)

theorem bit_orbit (a b c d : Bool) (h : ((a ^^ b) ^^ (c ^^ d)) = true) :
    sgn a + sgn b + sgn c + sgn d = 2 * sgn (a ^^ ((a ^^ b) && (a ^^ c))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [sgn]

/-- A non-affine Boolean quadratic admits a single explicit quadratic term
    whose deletion doubles its signed mass. -/
theorem peel {n} {f : Wire (Cube n)} (hf : Quadratic n f) (hna : ¬ Aff n f) :
    ∃ A B, Aff n A ∧ Aff n B ∧
      bias (bx f (ba A B)) = 2*bias f := by
  have hn : ¬ (∀ d, ∃ b, ∀ x, dif d f x = b) := fun h => hna (aff_if_diffs_const h)
  push_neg at hn
  obtain ⟨d,hd⟩ := hn
  let A := dif d f
  have ha : Aff n A := hf d
  have hx : ∃ x, A x ≠ A (origin n) := by
    obtain ⟨x,h⟩ := hd (A (origin n))
    exact ⟨x,h⟩
  obtain ⟨e,he⟩ := hx
  obtain ⟨b,hb⟩ := diff_aff ha e
  have zero_shift (s : Nat) (y : Cube s) : shift s (origin s) y = y := by
    induction s with
    | zero => rfl
    | succ s ih =>
      obtain ⟨t,y⟩ := y
      change (false ^^ t,shift s (origin s) y) = _
      simp only [ih,Bool.xor_false,Bool.false_xor]
  have bt : b=true := by
    have h := hb (origin n)
    change (A (origin n) ^^ A (shift n (origin n) e)) = b at h
    rw [zero_shift] at h
    cases u : A (origin n) <;> cases w : A e <;> simp_all
  let B := dif e f
  let g := bx f (ba A B)
  have orbit (x : Cube n) :
      sgn (f x) + sgn (f (shift n x d)) + sgn (f (shift n x e)) +
        sgn (f (shift n (shift n x e) d)) = 2 * sgn (g x) := by
    apply bit_orbit
    exact (hb x).trans bt
  have summed := total_congr orbit
  rw [total_add,total_add,total_add,total_smul] at summed
  have t0 := total_shift n d (fun x => sgn (f x))
  have t1 := total_shift n e (fun x => sgn (f x))
  have t2 := total_shift n e (fun x => sgn (f (shift n x d)))
  rw [t2,t0,t1] at summed
  refine ⟨A,B,ha,hf e,?_⟩
  change total n (fun x => sgn (g x)) = 2*total n (fun x => sgn (f x))
  omega

theorem bias_bound (n) (f : Wire (Cube n)) : |bias f| ≤ (2:Int)^n := by
  induction n with
  | zero => change |sgn (f ())| ≤ 2^0; cases f () <;> decide
  | succ n ih =>
    have h := abs_add_le (bias (fun x => f (false,x))) (bias (fun x => f (true,x)))
    have l := ih (fun x => f (false,x))
    have r := ih (fun x => f (true,x))
    change |bias (fun x => f (false,x)) + bias (fun x => f (true,x))| ≤ _
    rw [pow_succ]; omega

theorem one_product {n} {a b : Wire (Cube n)} (ha : Aff n a) (hb : Aff n b) :
    Can (Aff n) 1 (ba a b) := by
  apply (one_gate_form (affClosed n) _).2
  exact Or.inr ⟨a,b,zero,ha,hb,(affClosed n).nil,(bx_zero _).symm⟩

/-- Constructive spectral cost bound in the actual straight-line AND model. -/
theorem realize_bias {n k} {f : Wire (Cube n)} (hf : Quadratic n f)
    (hw : (2:Int)^n ≤ (2:Int)^k * |bias f|) : Budget (Aff n) k f := by
  induction k generalizing f with
  | zero =>
    by_cases ha : Aff n f
    · exact ⟨0,by omega,(zero_can _ _).2 ha⟩
    obtain ⟨a,b,_,_,he⟩ := peel hf ha
    have upper := bias_bound n (bx f (ba a b))
    rw [he,abs_mul] at upper
    norm_num at upper hw
    have p : (0:Int)<2^n := by positivity
    omega
  | succ k ih =>
    by_cases ha : Aff n f
    · exact ⟨0,by omega,(zero_can _ _).2 ha⟩
    obtain ⟨a,b,haa,hbb,he⟩ := peel hf ha
    have hq := quad_xor hf (quad_product haa hbb)
    have bound : (2:Int)^n ≤ 2^k * |bias (bx f (ba a b))| := by
      rw [he,abs_mul]; norm_num; rw [pow_succ,mul_assoc] at hw; exact hw
    obtain ⟨j,le,run⟩ := ih hq bound
    have rr := canXor (affClosed _) run (one_product haa hbb)
    rw [bx_assoc,bx_self,bx_comm,bx_zero] at rr
    exact ⟨j+1,by omega,rr⟩

/-- For any Boolean quadratic, this spectral threshold is both necessary and
    sufficient for raw multiplicative complexity at budget k. -/
theorem raw_spectral_iff {n k} (q : Wire (Cube n)) (hq : Quadratic n q) :
    Budget (Aff n) k q ↔ ∃ a, Aff n a ∧ (2:Int)^n ≤ 2^k * |bias (bx q a)| := by
  constructor
  · rintro ⟨j,hj,raw⟩
    obtain ⟨a,ha,h⟩ := common_cache_witness [] raw
    exact ⟨a,ha,h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1:Int)≤2) hj) (abs_nonneg _))⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨j,hj,raw⟩ := realize_bias (quad_xor hq (quad_aff ha)) h
    have r := freeShift (affClosed _) raw ha
    rw [bx_comm q a,← bx_assoc,bx_self,bx_zero] at r
    exact ⟨j,hj,r⟩

theorem quad_cache_parity {n} (C : List (Wire (Cube n))) (hc : ∀ p∈C, Quadratic n p)
    (t : Cube C.length) : Quadratic n (cacheParity C t) := by
  induction C with
  | nil => exact quad_aff (affClosed _).nil
  | cons p C ih =>
    obtain ⟨u,t⟩ := t
    have tail := ih (fun a ha => hc a (by simp [ha])) t
    cases u with
    | false => exact tail
    | true => exact quad_xor tail (hc p (by simp))

theorem quadratic_elimination {n k} (C : List (Wire (Cube n))) (hc : ∀ p∈C, Quadratic n p)
    (q : Wire (Cube n)) (hq : Quadratic n q) :
    Budget (withCache (Aff n) C) k q ↔ ∃ t, Budget (Aff n) k (bx q (cacheParity C t)) := by
  constructor
  · rintro ⟨j,hj,run⟩
    obtain ⟨a,t,ha,hw⟩ := parity_witness C run
    let r := bx q (bx a (cacheParity C t))
    obtain ⟨i,hi,raw⟩ := realize_bias
      (quad_xor hq (quad_xor (quad_aff ha) (quad_cache_parity C hc t))) hw
    have dec := freeShift (affClosed _) raw ha
    have e : bx a (bx q (bx a (cacheParity C t))) = bx q (cacheParity C t) := by
      funext x; simp only [bx]; cases a x <;> cases q x <;> cases cacheParity C t x <;> rfl
    rw [e] at dec
    exact ⟨t,i,hi.trans hj,dec⟩
  · rintro ⟨t,j,hj,h⟩
    exact ⟨j,hj,simulate_final C q t h⟩

#print axioms quadratic_elimination
#print axioms raw_spectral_iff
#print axioms realize_bias
#print axioms peel
end C02Quadratic
