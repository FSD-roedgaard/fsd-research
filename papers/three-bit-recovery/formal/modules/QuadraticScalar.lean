import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

noncomputable section
namespace Recovery.Quadratic

abbrev ZPair := ℤ × ℤ

def value (d:ℕ) (u:ZPair) : ℝ := u.1+u.2*Real.sqrt d

def plus (u v:ZPair):ZPair := (u.1+v.1,u.2+v.2)
def neg (u:ZPair):ZPair := (-u.1,-u.2)
def times (d:ℕ) (u v:ZPair):ZPair := (u.1*v.1+d*u.2*v.2,u.1*v.2+u.2*v.1)
def nonnegative (d:ℕ) (u:ZPair) : Bool :=
  if 0≤u.2 then
    if 0≤u.1 then true else decide (u.1^2≤(d:ℤ)*u.2^2)
  else if u.1<0 then false else decide ((d:ℤ)*u.2^2≤u.1^2)

theorem value_plus (d:ℕ) (u v:ZPair) : value d (plus u v)=value d u+value d v := by
  simp [value,plus];ring

theorem value_neg (d:ℕ) (u:ZPair) : value d (neg u) = -value d u := by
  simp [value,neg];ring

theorem value_times (d:ℕ) (u v:ZPair) : value d (times d u v)=value d u*value d v := by
  simp only [value,times,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have hd:=Real.sq_sqrt (show (0:ℝ)≤d by positivity)
  calc
    _ = (u.1:ℝ)*v.1+(u.2:ℝ)*v.2*(d:ℝ)+((u.1:ℝ)*v.2+(u.2:ℝ)*v.1)*Real.sqrt d := by ring
    _ = _ := by ring_nf;rw [hd]

theorem nonnegative_iff (d:ℕ) (u:ZPair) : nonnegative d u=true ↔ 0≤value d u := by
  rcases u with ⟨a,b⟩
  simp only [nonnegative,value]
  have hd : 0≤(d:ℝ):=by positivity
  have hs:=Real.sqrt_nonneg (d:ℝ)
  have hsq:=Real.sq_sqrt hd
  have bs : ((b:ℝ)*Real.sqrt d)^2=(d:ℝ)*(b:ℝ)^2 := by rw [mul_pow,hsq];ring
  by_cases hb:0≤b
  · rw [if_pos hb]
    have br:0≤(b:ℝ):=by exact_mod_cast hb
    have bp:=mul_nonneg br hs
    by_cases ha:0≤a
    · rw [if_pos ha];simp only [true_iff]
      have ar:0≤(a:ℝ):=by exact_mod_cast ha
      exact add_nonneg ar bp
    · rw [if_neg ha];simp only [decide_eq_true_eq]
      have ar:(a:ℝ)<0:=by exact_mod_cast lt_of_not_ge ha
      constructor
      · intro q
        have qr:(a:ℝ)^2≤(d:ℝ)*b^2:=by exact_mod_cast q
        nlinarith
      · intro pos
        have qr:(a:ℝ)^2≤(d:ℝ)*b^2:=by nlinarith [mul_nonneg pos (show 0≤(b:ℝ)*Real.sqrt d-(a:ℝ) by linarith)]
        exact_mod_cast qr
  · rw [if_neg hb]
    have br:(b:ℝ)<0:=by exact_mod_cast lt_of_not_ge hb
    have bp:=mul_nonpos_of_nonpos_of_nonneg br.le hs
    by_cases ha:a<0
    · rw [if_pos ha];simp only [Bool.false_eq_true,false_iff,not_le]
      have ar:(a:ℝ)<0:=by exact_mod_cast ha
      linarith
    · rw [if_neg ha];simp only [decide_eq_true_eq]
      have ar:0≤(a:ℝ):=by exact_mod_cast le_of_not_gt ha
      constructor
      · intro q
        have qr:(d:ℝ)*b^2≤(a:ℝ)^2:=by exact_mod_cast q
        nlinarith
      · intro pos
        have qr:(d:ℝ)*b^2≤(a:ℝ)^2:=by nlinarith [mul_nonneg pos (show 0≤(a:ℝ)-(b:ℝ)*Real.sqrt d by linarith)]
        exact_mod_cast qr

#print axioms value_times
#print axioms nonnegative_iff
end Recovery.Quadratic
