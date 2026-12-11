import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ObservationAffinity
open scoped BigOperators
variable {I : Type*} [Fintype I]

/-- Common outcome history is stored with its newest symbol first. -/
def affinity {O:Type*} [Fintype O] (x y:List O→O→ℝ) : ℕ→List O→ℝ
  | 0,_=>1
  | n+1,h=>∑i,(x h i*y h i)*affinity x y n (i::h)

theorem sequential {O:Type*} [Fintype O] (x y:List O→O→ℝ) (c:ℝ) (hc:0≤c)
    (hx:∀h i,0≤x h i) (hy:∀h i,0≤y h i)
    (localBound:∀h,c≤∑i,x h i*y h i) (n:ℕ) (h:List O) :
    c^n ≤ affinity x y n h := by
  induction n generalizing h with
  | zero=>simp [affinity]
  | succ n ih=>
    calc c^(n+1) = c*c^n := by ring
         _ ≤ (∑i,x h i*y h i)*c^n := mul_le_mul_of_nonneg_right (localBound h) (pow_nonneg hc _)
         _ = ∑i,(x h i*y h i)*c^n := by rw [Finset.sum_mul]
         _ ≤ affinity x y (n+1) h := Finset.sum_le_sum
             (fun i _=>mul_le_mul_of_nonneg_left (ih (i::h)) (mul_nonneg (hx h i) (hy h i)))

theorem variation (x y:I→ℝ) (hx:∀i,0≤x i) (hy:∀i,0≤y i)
    (px:(∑i,(x i)^2)=1) (py:(∑i,(y i)^2)=1) :
    ((∑i,|(x i)^2-(y i)^2|)/2)^2 ≤ 1-(∑i,x i*y i)^2 := by
  let a:=∑i,x i*y i
  have d:(∑i,|x i-y i|^2)=2-2*a := by
    have eq (i:I):|x i-y i|^2=(x i)^2+(y i)^2-2*(x i*y i) := by rw [sq_abs];ring
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,px,py,a];ring
  have e:(∑i,(x i+y i)^2)=2+2*a := by
    have eq (i:I):(x i+y i)^2=(x i)^2+(y i)^2+2*(x i*y i) := by ring
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,px,py,a];ring
  have v (i:I):|(x i)^2-(y i)^2|=|x i-y i| * (x i+y i) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (hx i) (hy i))];ring
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i=>|x i-y i|) (fun i=>x i+y i)
  rw [d,e] at cs
  simp only [v];change _ ≤ 1-a^2;nlinarith [cs]


#print axioms sequential
#print axioms variation
end ObservationAffinity
