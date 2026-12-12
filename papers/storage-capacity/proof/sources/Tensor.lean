import Universal
import Combine

namespace Capacity
open Finset
open scoped Classical
noncomputable section

def blockValue (r x y z w : ℝ) : ℝ :=
  (((x+y+z+w)/4)^2)^r + (((x+y+z-w)/4)^2)^r +
  (((x+y-z+w)/4)^2)^r + (((x+y-z-w)/4)^2)^r +
  (((x-y+z+w)/4)^2)^r + (((x-y+z-w)/4)^2)^r +
  (((x-y-z+w)/4)^2)^r + (((x-y-z-w)/4)^2)^r

def sectionAt (m : ℕ) (f : Word (2*(m+1)) → ℝ) (s t : Bool) (x : Word (2*m)) := f (s,t,x)

theorem breakAvg (n : ℕ) (f : Word (n+2) → ℝ) :
    avg f = (avg (fun x : Word n => f (false,false,x)) +
      avg (fun x : Word n => f (false,true,x)) +
      avg (fun x : Word n => f (true,false,x)) +
      avg (fun x : Word n => f (true,true,x))) / 4 := by
  change (∑ x : Bool × Bool × Word n, f x) / (Fintype.card (Word (n+2)) : ℝ) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,avg,cardWord,Nat.cast_pow,Nat.cast_ofNat,pow_add,Nat.cast_mul]
  ring

def piece (m) (f : Word (2*(m+1)) → ℝ) (s t : Bool) (i : Word m × Word (2*m)) :=
  T m (sectionAt m f s t) i.1 i.2

theorem step (m) (f : Word (2*(m+1)) → ℝ) (d i j : Bool) (c : Word m) (a : Word (2*m)) :
    T (m+1) f (d,c) (i,j,a) = (piece m f false false (c,a) +
      sign j * piece m f false true (c,a) + sign i * piece m f true false (c,a) +
      (sign d * sign i * sign j) * piece m f true true (c,a))/4 := by
  unfold T
  rw [breakAvg (2*m)]
  have pairChi (s t : Bool) (x : Word (2*m)) : chi (2*(m+1)) (i,j,a) (s,t,x) =
      sign (i && s) * (sign (j && t) * chi (2*m) a x) := rfl
  simp only [piece,T,sectionAt,phase,pairChi,Bool.and_true,Bool.and_false,sign,
    Bool.false_and, Bool.false_eq_true,if_false,one_mul,mul_one]
  simp only [avg,←mul_div_assoc,mul_sum,←add_div,←sum_add_distrib]
  apply congrArg (fun t : ℝ => (t / (Fintype.card (Word (2*m)) : ℝ)) / 4)
  apply sum_congr rfl
  intro x _
  ring

set_option maxHeartbeats 500000 in
theorem regroup (m) (r : ℝ) (f : Word (2*(m+1)) → ℝ) :
    (∑ c, ∑ a, ((T (m+1) f c a)^2)^r) =
      ∑ x : Word m × Word (2*m), blockValue r (piece m f false false x)
        (piece m f false true x) (piece m f true false x) (piece m f true true x) := by
  change (∑ c : Bool × Word m, ∑ a : Bool × Bool × Word (2*m), ((T (m+1) f c a)^2)^r) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  rw [step m f true true true c a,
      step m f true true false c a,
      step m f true false true c a,
      step m f true false false c a,
      step m f false true true c a,
      step m f false true false c a,
      step m f false false true c a,
      step m f false false false c a]
  generalize piece m f false false (c,a) = w₀
  generalize piece m f false true (c,a) = w₁
  generalize piece m f true false (c,a) = w₂
  generalize piece m f true true (c,a) = w₃
  simp only [blockValue,sign,if_true,Bool.false_eq_true,if_false,neg_mul,one_mul,
    mul_one,mul_neg,neg_neg,←sub_eq_add_neg]
  ac_rfl

theorem tensor (m : ℕ) (r : ℝ) (hr : 1 ≤ r)
    (localRow : ∀ x y z w : ℝ, blockValue r x y z w ≤
      (1+(4:ℝ)^(1-r))*((x^2+y^2+z^2+w^2)/4)^r) : TransformBound m r := by
  induction m with
  | zero =>
    intro f
    simp [T,phase,chi,avg,Word]
  | succ m ih =>
    intro f
    let D : ℝ := 1+(4:ℝ)^(1-r)
    let M (s t : Bool) := avg fun x => (sectionAt m f s t x)^2
    have pos (s t : Bool) : 0 ≤ M s t :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have env (s t : Bool) : (∑ x, ((piece m f s t x)^2)^r) ≤ D^m * (M s t)^r := by
      rw [Fintype.sum_prod_type]
      exact ih (sectionAt m f s t)
    have hd : 0 ≤ D := by unfold D; positivity
    have w := four_mix hr (pow_nonneg hd m) (piece m f false false) (piece m f false true)
      (piece m f true false) (piece m f true true)
      _ _ _ _ (pos false false) (pos false true) (pos true false) (pos true true)
      (env false false) (env false true) (env true false) (env true true)
    rw [regroup,breakAvg (2*m),pow_succ',mul_assoc]
    refine (sum_le_sum (s:=univ) (fun i _ => localRow
      (piece m f false false i) (piece m f false true i)
      (piece m f true false i) (piece m f true true i))).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left w hd

#print axioms step
#print axioms regroup
#print axioms tensor
end
end Capacity
