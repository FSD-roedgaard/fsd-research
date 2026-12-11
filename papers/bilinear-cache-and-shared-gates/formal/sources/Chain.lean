import QuadraticElimination
import Mathlib.Data.Int.LeastGreatest

/-! A normalized fresh chain strictly loses correlation budget. The prefix
and the network independent of the chosen terminal gate are actual C01 runs. -/
namespace C03Chain
open C01 C01Lift C02Quadratic C02Feature

theorem max_bias {n} (p : Wire (Cube n)) {S : Wire (Cube n) → Prop} (cs : Closed S) :
    ∃ f, S f ∧ ∀ g, S g → |bias (bx p g)| ≤ |bias (bx p f)| := by
  classical
  let P := fun z : Int => ∃ g, S g ∧ |bias (bx p g)| = z
  have hb : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨(2:Int)^n, ?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact bias_bound n _
  obtain ⟨v, hv, hm⟩ := Int.exists_greatest_of_bdd hb (show ∃ z, P z from ⟨_,zero,cs.nil,rfl⟩)
  obtain ⟨f,hf,rfl⟩ := hv
  exact ⟨f,hf,fun g hg => hm _ ⟨g,hg,rfl⟩⟩

def tag {X} (z : Wire X) (u : Bool) (f : Wire X) := if u then bx f z else f

theorem tag_xor {X} (z f g : Wire X) (u v : Bool) :
    bx (tag z u f) (tag z v g) = tag z (u ^^ v) (bx f g) := by
  funext x
  cases u <;> cases v <;> simp [tag,bx] <;>
    cases f x <;> cases g x <;> cases z x <;> decide

theorem four_abs {n} (g a b : Wire (Cube n)) :
    2*|bias (bx g (ba a b))| ≤
    |bias g| + |bias (bx g a)| + |bias (bx g b)| + |bias (bx (bx g a) b)| := by
  have h := gateBias g a b
  rw [←abs_of_nonneg (show (0:Int) ≤ 2 by decide),←abs_mul,h]
  have h1 := abs_add_le (bias g) (bias (bx g a))
  have h2 := abs_add_le (bias g+bias (bx g a)) (bias (bx g b))
  have h3 := abs_add_le (bias g+bias (bx g a)+bias (bx g b)) (-bias (bx (bx g a) b))
  simp only [neg_one_mul,abs_neg] at *
  omega

theorem pair_bound {n} (p : Wire (Cube n)) {T : Wire (Cube n) → Prop} (ct : Closed T)
    {a b u v} (ha : T a) (hb : T b) (hu : T u) (hv : T v)
    {g} (hg : adjoin T (ba a b) g) :
    ∃ f, T f ∧ |bias (bx (bx p (ba (bx u (ba a b)) v)) g)| ≤ 3*|bias (bx p f)| := by
  let z := ba a b
  obtain ⟨f,hf,best⟩ := max_bias p ct
  refine ⟨f,hf,?_⟩
  have tbound (w) (hw : T w) (c : Bool) :
      |bias (bx p (tag z c w))| ≤ (if c then 2 else 1) * |bias (bx p f)| := by
    cases c with
    | false => simpa [tag] using best w hw
    | true =>
      obtain ⟨h,hh,hs⟩ := gate_witness ct p ha hb (Or.inr ⟨w,hw,rfl⟩ :
          adjoin T (ba a b) (bx w (ba a b)))
      have bh := best h hh
      change |bias (bx p (bx w (ba a b)))| ≤ 2 * |bias (bx p f)|
      omega
  obtain ⟨d,hd,c,he⟩ : ∃ d, T d ∧ ∃ c, g = tag z c d := by
    rcases hg with h | ⟨d,h,eq⟩
    · exact ⟨g,h,false,rfl⟩
    · exact ⟨d,h,true,eq⟩
  have h := four_abs (bx p (tag z c d)) (tag z true u) (tag z false v)
  simp only [bx_assoc,tag_xor] at h
  have e : bx (bx p (ba (bx u (ba a b)) v)) g =
      bx (bx p (tag z c d)) (ba (tag z true u) (tag z false v)) := by
    rw [he]
    funext x
    change ((p x ^^ _) ^^ _) = ((p x ^^ _) ^^ _)
    rw [Bool.xor_right_comm]
    rfl
  rw [e,bx_assoc]
  have h0 := tbound d hd c
  have h1 := tbound (bx d u) (ct.xor hd hu) (c ^^ true)
  have h2 := tbound (bx d v) (ct.xor hd hv) (c ^^ false)
  have h3 := tbound (bx d (bx u v)) (ct.xor hd (ct.xor hu hv)) (c ^^ (true ^^ false))
  cases c <;> simp only [Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,one_mul] at * <;> omega

/-- The selected terminal product has exactly one tagged operand after the
identity AB=A(A+B)+A. Other gates on the tagged prefix may share arbitrarily. -/
theorem chain_witness {n l s} (S T : Wire (Cube n) → Prop) (cs : Closed S)
    (run : Run S l T) {a b u v} (ha : T a) (hb : T b) (hu : T u) (hv : T v)
    {tail} (rest : Can (adjoin T (ba a b)) s tail) (p : Wire (Cube n)) :
    ∃ f, S f ∧ |bias (bx p (bx (ba (bx u (ba a b)) v) tail))| ≤
        3 * 2^(l+s) * |bias (bx p f)| := by
  obtain ⟨V,rr,vt⟩ := rest
  have ct := runClosed run cs
  obtain ⟨g,hg,hs⟩ := run_witness (adjoinClosed ct _) rr (bx p (ba (bx u (ba a b)) v)) vt
  obtain ⟨h,hh,hp⟩ := pair_bound p ct ha hb hu hv hg
  obtain ⟨f,hf,hl⟩ := run_witness cs run p hh
  refine ⟨f,hf,?_⟩
  rw [←bx_assoc]
  calc
    _ ≤ _ := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (show (0:Int) ≤ 2^s by positivity)
    _ ≤ 2^s * (3 * (2^l * |bias (bx p f)|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by decide)) (by positivity)
    _ = _ := by rw [pow_add];ring

/-- Re-encode a gate with a tagged input on *both* operands. The output
affine term absorbs the tagged operand on the right. -/
theorem both_tagged {X} (u v z : Wire X) :
    ba (bx u z) (bx v z) = bx (ba (bx u z) (bx u v)) (bx u z) := by
  funext x
  cases a : u x <;> cases b : v x <;> cases c : z x <;> simp [bx,ba,a,b,c]

/-- A strict spectral threshold saves a full gate on a quadratic residual,
including the threshold case at k = 0. -/
theorem realize_strict {n k} {f : Wire (Cube n)} (hf : Quadratic n f)
    (hw : (2:Int)^n < (2:Int)^(k+1) * |bias f|) : Budget (Aff n) k f := by
  induction k generalizing f with
  | zero =>
    by_cases ha : Aff n f
    · exact ⟨0,by omega,(zero_can _ _).2 ha⟩
    obtain ⟨a,b,_,_,he⟩ := peel hf ha
    have bound := bias_bound n (bx f (ba a b))
    rw [he,abs_mul] at bound
    norm_num at hw bound
    omega
  | succ k ih =>
    by_cases ha : Aff n f
    · exact ⟨0,by omega,(zero_can _ _).2 ha⟩
    obtain ⟨a,b,haa,hbb,he⟩ := peel hf ha
    have hq := quad_xor hf (quad_product haa hbb)
    have bound : (2:Int)^n < 2^(k+1) * |bias (bx f (ba a b))| := by
      rw [he,abs_mul]; norm_num; rw [pow_succ (2:Int) (k+1),mul_assoc] at hw
      exact hw
    obtain ⟨j,hj,run⟩ := ih hq bound
    have rr := canXor (affClosed _) run (one_product haa hbb)
    rw [bx_assoc,bx_self,bx_comm,bx_zero] at rr
    exact ⟨j+1,by omega,rr⟩

/-- Operational certificate for a tagged fresh AND feeding a terminal AND.
The chronological prefix uses l gates. Up to s other ANDs and the final
affine term are allowed on the prefix and tagged wire. -/
inductive Chain {n} (S : Wire (Cube n) → Prop) : Nat → Wire (Cube n) → Prop
  | terminal {l s T a b u v tail} :
      Run S l T → T a → T b → T u → T v →
      Can (adjoin T (ba a b)) s tail →
      Chain S (l+s+2) (bx (ba (bx u (ba a b)) v) tail)

/-- Every quadratic-bank decoder with a normalized fresh dependency has
a strictly shorter final-XOR decoder for the *same physical bank*. -/
theorem chain_quadratic_saving {n k} (C : List (Wire (Cube n)))
    (hc : ∀ p∈C, Quadratic n p) (q : Wire (Cube n)) (hq : Quadratic n q)
    (ch : Chain (withCache (Aff n) C) k q) :
    ∃ t, Budget (Aff n) (k-1) (bx q (cacheParity C t)) := by
  cases ch with
  | @terminal l s T a b u v tail pre ha hb hu hv rest =>
    let q := bx (ba (bx u (ba a b)) v) tail
    have cw := chain_witness _ _ (cacheClosed (affClosed _) C) pre ha hb hu hv rest q
    change ∃ f, withCache (Aff n) C f ∧ |bias (bx q q)| ≤ _ * |bias (bx q f)| at cw
    obtain ⟨f,hf,hw⟩ := cw
    rw [bx_self,bias_zero,abs_of_nonneg (by positivity)] at hw
    obtain ⟨aa,t,haa,rfl⟩ := (span_iff (Aff n) C f).mp hf
    let r := bx q (bx aa (cacheParity C t))
    have rq : Quadratic n r := quad_xor hq (quad_xor (quad_aff haa) (quad_cache_parity C hc t))
    change (2:Int)^n ≤ 3*2^(l+s)*|bias r| at hw
    have hpos : (0:Int) < 2^n := by positivity
    have hs : (2:Int)^n < 2^((l+s+1)+1) * |bias r| := by
      rw [pow_succ (2:Int) (l+s+1),pow_succ (2:Int) (l+s)]
      nlinarith only [hw,hpos]
    obtain ⟨j,hj,raw⟩ := realize_strict rq hs
    have dec := freeShift (affClosed _) raw haa
    have e : bx aa r = bx q (cacheParity C t) := by
      funext x; simp only [r,bx]; cases aa x <;> cases q x <;> cases cacheParity C t x <;> rfl
    rw [e] at dec
    exact ⟨t,j,by omega,dec⟩

/-- A genuine dependency cannot occur in a minimum-size decoder described
by this normalized representation. -/
theorem chain_not_minimal {n k} (C : List (Wire (Cube n)))
    (hc : ∀ p∈C, Quadratic n p) (q : Wire (Cube n)) (hq : Quadratic n q)
    (ch : Chain (withCache (Aff n) C) k q) :
    Budget (withCache (Aff n) C) (k-1) q :=
  (quadratic_elimination C hc q hq).2 (chain_quadratic_saving C hc q hq ch)

#print axioms chain_witness
#print axioms both_tagged
#print axioms realize_strict
#print axioms chain_quadratic_saving
#print axioms chain_not_minimal
end C03Chain
