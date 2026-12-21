import Adjacent
import Transfer
import Trace

/- The analytic part of the argument supplies the data below on each
   ensemble whose ratio exceeds one. The symbol f is the full ratio.
   The inequality f ≤ e is obtained after compression and scaling.
   This file checks a uniform LUB argument in addition to the per-input
   algebra. None of the hypotheses represents the desired ordering. -/
namespace ListComparison

def InputBound (N u f : ℝ) : Prop :=
  f ≤ 1 ∨ ∃ (z r d w e l b : ℝ)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (Q : SymForm V) (y v : V),
      0 ≤ z ∧ 0 ≤ l ∧ f ≤ e ∧ e = (1+z)^2 ∧
      r ≤ (N-1)*d ∧ z^2 ≤ r ∧
      w = (1+u)*r + u*(1+u) - u*e ∧
      (1-u^2)*quad Q v = 2*l ∧
      quad Q (y-v) = 2*l+2*b ∧
      quad Q (y+u • v) ≤ w+d+u^2*l-2*u*b ∧
      r+d ≤ u^2*(1+l)

theorem compare_uniform {N u c p C D : ℝ}
    (hN : 3 ≤ N) (hu : 0 < u) (hu1 : u < 1)
    (hc : 0 ≤ c) (hc2 : N*c^2 = (N-2)*u^2+1)
    (hp : 0 ≤ p) (hp2 : (N-1)*(p+1-u)^2+p^2 = N-1)
    (lower : (1+c)^2 ≤ D)
    {ι : Type} (f : ι → ℝ)
    (least : ∀ B : ℝ, 0 ≤ B → (∀ i, f i ≤ B) → C ≤ B)
    (data : ∀ i, InputBound N u (f i)) :
    C < D := by
  have hp' : p < c := adjacent hN hu hu1 hc hp hc2 hp2.le
  have hsep : (1+p)^2 < (1+c)^2 := by
    linarith only [mul_pos (sub_pos.mpr hp') (show 0 < 2+c+p by linarith)]
  apply lt_of_le_of_lt (least ((1+p)^2) (sq_nonneg _) ?_) (lt_of_lt_of_le hsep lower)
  intro i
  rcases data i with hi | ⟨z,r,d,w,e,l,b,V,g,a,Q,y,v,hz,hl,hf,he,hr,hzr,hw,hpin,hdiff,hdom,hmass⟩
  · linarith only [hi,hp,sq_nonneg p]
  · have hk := trace_transfer Q y v hu hu1 hl hpin hdiff hdom hmass
    have hpoly := transfer hu hu1 hN hz he hr hzr hw hk
    have hzp : z ≤ p := by
      by_contra! bad
      have h1 : 0 < (N-1)*(z-p)*(z+p+2-2*u) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith only [hpoly,hp2,h1,mul_nonneg (sub_nonneg.mpr bad.le) (add_nonneg hz hp)]
    linarith only [he,hf,mul_nonneg (sub_nonneg.mpr hzp) (show 0 ≤ 2+p+z by linarith)]
#print axioms compare_uniform
end ListComparison
