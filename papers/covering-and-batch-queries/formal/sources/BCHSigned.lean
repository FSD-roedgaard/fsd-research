import Lift
import Gram
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import BCHConclude
namespace C01Certified
open C01 C01Lift C01Gram

theorem generalGram {n m : Nat} (v : Nat → Nat → Int) {s u d : Int} (hs : 0 ≤ s)
    (corr : ∀ i, i<m → s ≤ sm n (v i))
    (diag : ∀ i, i<m → sm n (fun x => v i x*v i x) ≤ d)
    (off : ∀ i j, i<m → j<m → i≠j → sm n (fun x => v i x*v j x) ≤ u) :
    ((m:Int)*s)^2 ≤ (n:Int) * ((m:Int)*(d+((m:Int)-1)*u)) := by
  let f := fun x => sm m (fun i => v i x)
  have hlow : (m:Int)*s ≤ sm n f := by
    rw [← sm_const]
    change _ ≤ sm n (fun x => sm m (fun i => v i x))
    rw [sm_swap]
    exact sm_le corr
  have hlo0 : (0:Int) ≤ (m:Int)*s := mul_nonneg (by omega) hs
  have hlow2 := mul_self_le_mul_self hlo0 hlow
  have hex : sm n (fun x => f x*f x) =
      sm m (fun i => sm m (fun j => sm n (fun x => v i x * v j x))) := by
    calc
      _ = sm n (fun x => sm m (fun i => sm m (fun j => v i x * v j x))) := by
        apply sm_congr
        intro x hx
        simp only [sm_mul]
        calc
          f x*f x = sm m (fun i => (f x)*v i x) := by rw [sm_mul]
          _ = _ := by apply sm_congr; intro i hi; exact mul_comm _ _
      _ = _ := by rw [sm_swap]; apply sm_congr; intro i hi; rw [sm_swap]
  have hrow (i : Nat) (hi : i<m) :
      sm m (fun j => sm n (fun x => v i x*v j x)) ≤ d+((m:Int)-1)*u := by
    rw [← sm_diag m i hi]
    apply sm_le
    intro j hj
    by_cases hh : j=i
    · subst j; simp; exact diag i hi
    · simp [hh]; exact off i j hi hj (Ne.symm hh)
  have hupper := sm_le hrow
  rw [sm_const] at hupper
  have hfinal := mul_le_mul_of_nonneg_left hupper (show (0:Int) ≤ n by omega)
  have hv := variance n f
  rw [hex] at hv
  nlinarith


def decode : (n : Nat) → Nat → Cube n
  | 0, _ => ()
  | n+1, j => if j<2^n then (false,decode n j) else (true,decode n (j-2^n))

theorem sm_split (a b : Nat) (f : Nat → Int) :
    sm (a+b) f = sm a f + sm b (fun j => f (a+j)) := by
  induction b with
  | zero => simp [sm]
  | succ b ih =>
    change sm (a+b) f + f (a+b) = sm a f + (sm b (fun j => f (a+j)) + f (a+b))
    rw [ih,add_assoc]

theorem total_enum (n : Nat) (f : Cube n → Int) :
    sm (2^n) (fun j => f (decode n j)) = total n f := by
  induction n with
  | zero => simp [decode,total,sm]
  | succ n ih =>
    have hpow : 2^(n+1) = 2^n + 2^n := by rw [pow_succ]; omega
    rw [hpow, sm_split]
    change _ = total n _ + total n _
    congr 1
    · rw [← ih]; apply sm_congr; intro j hj; simp [decode,hj]
    · rw [← ih]; apply sm_congr; intro j hj; simp [decode]

theorem total_const (n : Nat) (a : Int) : total n (fun _ => a) = (2:Int)^n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,pow_succ]; ring

def orient (a : Int) := if 0 ≤ a then (1:Int) else -1
theorem orient_mul (a : Int) : orient a * a = |a| := by
  by_cases h : 0≤a <;> simp [orient,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
theorem orientation (a : Int) : orient a=1 ∨ orient a= -1 := by
  by_cases h : 0≤a <;> simp [orient,h]
theorem signprod (q a p r b : Bool) :
    sgn (q ^^ (a ^^ p)) * sgn (r ^^ (b ^^ p)) = sgn ((q ^^ a) ^^ (r ^^ b)) := by
  cases q <;> cases a <;> cases p <;> cases r <;> cases b <;> decide

/-- All masks in this indexed collection share a signed correlation witness with
    the identical fixed Boolean cache parity p. -/
theorem cluster {m k h M : Nat} (mask : Nat → Cube m)
    (a : Nat → Wire (Cube (pairN m))) (p : Wire (Cube (pairN m)))
    (aff : ∀ i, i<M → Aff _ (a i))
    (cor : ∀ i, i<M → (2:Int)^pairN m ≤ 2^k * |bias (bx (pairQ m (mask i)) (bx (a i) p))|)
    (dist : ∀ i j, i<M → j<M → i≠j → h ≤ active m (addMask m (mask i) (mask j)))
    (hh : h=2*k+1) :
    M ≤ 2^(2*k+1)-1 := by
  let n := pairN m
  let N : Int := 2^n
  let K : Int := 2^k
  let H : Int := 2^h
  let q := fun i => pairQ m (mask i)
  let f := fun i => bx (q i) (bx (a i) p)
  let t := fun i => orient (bias (f i))
  let v := fun i x => (K*H*t i)*sgn (f i (decode n x))
  have Npos : 0<N := by dsimp [N]; positivity
  have Kpos : 0<K := by dsimp [K]; positivity
  have Hpos : 0<H := by dsimp [H]; positivity
  have NK : (↑(2^n:Nat):Int)=N := by simp [N]
  have hc (i : Nat) (hi : i<M) : H*N ≤ sm (2^n) (v i) := by
    change _ ≤ sm (2^n) (fun x => _ * sgn (f i (decode n x)))
    rw [sm_mul,total_enum n (fun x => sgn (f i x))]
    change _ ≤ K*H*t i*bias (f i)
    have hw := cor i hi
    change N ≤ K*|bias (f i)| at hw
    have ht : t i*bias (f i)=|bias (f i)| := orient_mul _
    nlinarith [mul_le_mul_of_nonneg_left hw Hpos.le, congrArg (fun z : Int => (K*H)*z) ht]
  have hd (i : Nat) (hi : i<M) : sm (2^n) (fun x => v i x*v i x) = (K*H)^2*N := by
    calc
      _ = sm (2^n) (fun _ => (K*H)^2) := by
        apply sm_congr; intro x hx
        rcases orientation (bias (f i)) with ho | ho <;>
          cases he:f i (decode n x) <;> simp [v,t,ho,he,sgn] <;> ring
      _ = _ := by rw [sm_const,NK]; ring
  have he (i j : Nat) (hi : i<M) (hj : j<M) (hne : i≠j) :
      sm (2^n) (fun x => v i x*v j x) ≤ K^2*H*N := by
    let z := bx (bx (q i) (a i)) (bx (q j) (a j))
    have hdr := dist i j hi hj hne
    have hpow : H ≤ (2:Int)^(active m (addMask m (mask i) (mask j))) :=
      pow_le_pow_right₀ (by decide) hdr
    have coh := shifted_pair_coherence m (mask i) (mask j) (a i) (a j) (aff i hi) (aff j hj)
    have cb : H*|bias z| ≤ N := (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans coh
    have prod : sm (2^n) (fun x => v i x*v j x) = (K^2*H^2*t i*t j)*bias z := by
      calc
        _ = sm (2^n) (fun x => (K^2*H^2*t i*t j)*sgn (z (decode n x))) := by
          apply sm_congr; intro x hx
          have id := signprod (q i (decode n x)) (a i (decode n x)) (p (decode n x))
            (q j (decode n x)) (a j (decode n x))
          change sgn (f i (decode n x))*sgn (f j (decode n x))=sgn (z (decode n x)) at id
          dsimp only [v]; rw [← id]; ring
        _ = _ := by rw [sm_mul,total_enum n (fun x => sgn (z x))]; rfl
    rw [prod]
    have plus : t i*t j*bias z ≤ |bias z| := by
      rcases orientation (bias (f i)) with ha|ha <;> rcases orientation (bias (f j)) with hb|hb <;>
        simp [t,ha,hb,le_abs_self,neg_le_abs]
    have b1 := mul_le_mul_of_nonneg_left cb (show 0≤K^2*H by positivity)
    have b2 := mul_le_mul_of_nonneg_left plus (show 0≤K^2*H^2 by positivity)
    nlinarith only [b1,b2]
  have G := generalGram v (mul_nonneg Hpos.le Npos.le) hc (fun i hi => (hd i hi).le) he
  rw [NK] at G
  by_cases zm : M=0
  · simp [zm]
  have pm : (0:Int) < M := by exact_mod_cast Nat.pos_of_ne_zero zm
  have factor : (0:Int) < (M:Int)*H*N^2 := by positivity
  have reduced : (M:Int)*H ≤ K^2*(H+M-1) := by
    apply le_of_mul_le_mul_left _ factor
    calc
      _ = ((M:Int)*(H*N))^2 := by ring
      _ ≤ _ := G
      _ = _ := by ring
  have hk : H=2*K^2 := by
    dsimp [H,K]
    rw [hh, pow_succ, show 2*k=k*2 by omega, pow_mul]
    ring
  have fin : (M:Int) ≤ H-1 := by
    apply le_of_mul_le_mul_left _ (show 0<K^2 by positivity)
    nlinarith only [reduced,congrArg (fun a : Int => (M:Int)*a) hk]
  dsimp [H] at fin
  rw [hh] at fin
  have ca : (↑(2^(2*k+1):Nat):Int) = 2^(2*k+1) := by simp
  omega

theorem complete {m k : Nat} (C : List (Wire (Cube (pairN m))))
    (cheap : ∀ w, Can (withCache (Aff _) C) k (pairQ m w)) :
    m ≤ C.length + k*(m.log2 + 1 + 2) :=
  C01BCH.conclude (s := m.log2+1) (by omega) Nat.lt_log2_self C cheap
    (fun mask a p aff cor dist => cluster mask a p aff cor dist rfl)

#print axioms complete
end C01Certified
