import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite signed-vector version of the coherence/packing
    inequality, with integer inner products and exact exponent arithmetic. -/
namespace C01Gram

def sm : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sm n f + f n

theorem sm_congr {n} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sm n f = sm n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sm]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sm_le {n} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sm n f ≤ sm n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [sm]
    exact add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sm_const (n : Nat) (a : Int) : sm n (fun _ => a) = (n:Int)*a := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp [sm, ih, add_mul]

theorem sm_add (n : Nat) (f g : Nat → Int) :
    sm n (fun i => f i+g i) = sm n f + sm n g := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih]; ring

theorem sm_mul (n : Nat) (a : Int) (f : Nat → Int) :
    sm n (fun i => a*f i) = a*sm n f := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp [sm,ih,mul_add]

theorem sm_swap (n m : Nat) (f : Nat → Nat → Int) :
    sm n (fun x => sm m (f x)) = sm m (fun i => sm n (fun x => f x i)) := by
  induction n with
  | zero => simp [sm,sm_const]
  | succ n ih => simp only [sm, ih, sm_add]

theorem variance (n : Nat) (f : Nat → Int) :
    sm n f * sm n f ≤ (n:Int)*sm n (fun x => f x*f x) := by
  let s := sm n f
  let a : Int := n
  have h : sm n (fun _ => (0:Int)) ≤ sm n (fun x => (a*f x-s)^2) :=
    sm_le (fun i _ => sq_nonneg _)
  have e : sm n (fun x => (a*f x-s)^2) =
      a^2 * sm n (fun x => f x*f x) + (-2*a*s)*s + a*s^2 := by
    calc
      _ = sm n (fun x => (a^2*(f x*f x) + (-2*a*s)*(f x)) + s^2) :=
        sm_congr (fun i _ => by ring)
      _ = _ := by simp only [sm_add, sm_mul, sm_const, s, a]
  rw [sm_const,e] at h
  by_cases hz : n = 0
  · subst n; simp [sm]
  have ha : a > 0 := by dsimp [a]; omega
  have hmul : (0:Int) ≤ a*(a*sm n (fun x => f x*f x)-s*s) := by nlinarith [h]
  have hr : 0 ≤ a*sm n (fun x => f x*f x)-s*s := nonneg_of_mul_nonneg_right hmul ha
  dsimp [a,s] at hr
  linarith

theorem sm_diag (n i : Nat) {a b : Int} (hi : i < n) :
    sm n (fun j => if j=i then a else b) = a+((n:Int)-1)*b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n=i
    · subst i
      have hz := sm_congr (n:=n) (f:=fun j => if j=n then a else b)
        (g:=fun _ => b) (fun j hj => by simp [Nat.ne_of_lt hj])
      simp [sm,hz,sm_const]; ring
    · have hi' : i<n := by omega
      simp [sm, he, ih hi']; ring

/-- v may already be multiplied pointwise by the common Boolean phase and
    oriented; these two operations preserve the requirements on Gram entries. -/
theorem packing {n m : Nat} (v : Nat → Nat → Int) {s u : Int} (hs : 0 ≤ s)
    (corr : ∀ i, i<m → s ≤ sm n (v i))
    (diag : ∀ i, i<m → sm n (fun x => v i x*v i x) ≤ (n:Int))
    (off : ∀ i j, i<m → j<m → i≠j → sm n (fun x => v i x*v j x) ≤ u) :
    ((m:Int)*s)^2 ≤ (n:Int) * ((m:Int)*((n:Int)+((m:Int)-1)*u)) := by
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
      sm m (fun j => sm n (fun x => v i x*v j x)) ≤ (n:Int)+((m:Int)-1)*u := by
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

theorem exponent_count (b k s m : Nat)
    (h : 2^m ≤ 2^(k*s) * (2^b * (2^(2*k+1)-1))) : m ≤ b+k*(s+2) := by
  have hpow : 0 < 2^(2*k+1) := Nat.two_pow_pos _
  have hlt : 2^(2*k+1)-1 < 2^(2*k+1) := by omega
  have hlt' : 2^m < 2^(k*s) * (2^b * 2^(2*k+1)) :=
    lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos b)) (Nat.two_pow_pos _))
  rw [← Nat.pow_add, ← Nat.pow_add] at hlt'
  have hr := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt'
  rw [Nat.mul_add, Nat.mul_comm k 2]
  omega

#print axioms packing
#print axioms exponent_count
end C01Gram
