import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The application takes V to be the real space of self-adjoint
   matrices, Q(X,Y)=Re tr T X Y. Neither matrix multiplication nor
   products of positive operators are presumed commutative. -/
namespace ListComparison

structure SymForm (V : Type) [AddCommGroup V] [Module ℝ V] where
  b : V → V → ℝ
  refl : ∀ x y, b x y = b y x
  add : ∀ x y z, b (x+y) z = b x z + b y z
  scale : ∀ (c : ℝ) x y, b (c • x) y = c * b x y
  pos : ∀ x, 0 ≤ b x x

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def quad (Q : SymForm V) (x : V) : ℝ := Q.b x x

theorem expand (Q : SymForm V) (y z : V) (u : ℝ) :
    quad Q (y+u • z) = quad Q y + 2*u*Q.b y z + u^2*quad Q z := by
  unfold quad
  rw [Q.add, Q.scale, Q.refl y (y+u • z), Q.refl z (y+u • z),
    Q.add, Q.add, Q.scale, Q.scale, Q.refl z y]
  ring

theorem polar (Q : SymForm V) (y z : V) (u : ℝ) :
    quad Q (y+u • z) = (1+u)*quad Q y + u*(1+u)*quad Q z - u*quad Q (y-z) := by
  rw [expand, sub_eq_add_neg y z, ← neg_one_smul ℝ z, expand]
  ring

/- Normalized off Z has squared norm one. l,d,r,w are squared norms
   of L, M, off Y, off W. b is tr LM. hpin, hdiff and hwt are the
   applications of the block pinching and the Sylvester equation.
   hdom expresses T ≤ I on W. hmass uses positivity of tr F Y. -/
theorem trace_transfer (Q : SymForm V) (y z : V)
    {u l d r w b : ℝ} (hu : 0 < u) (hu1 : u < 1) (hl : 0 ≤ l)
    (hpin : (1-u^2)*quad Q z = 2*l)
    (hdiff : quad Q (y-z) = 2*l+2*b)
    (hdom : quad Q (y+u • z) ≤ w+d+u^2*l-2*u*b)
    (hmass : r+d ≤ u^2*(1+l)) :
    r+u*d ≤ u^2+(1-u)*w := by
  have ht : 0 < 1-u := by linarith
  have htq : 0 ≤ quad Q y := Q.pos y
  have hfactor : (1-u)*(d+w) = u^2*(1+u)*l +
      (1-u)*((1+u)*quad Q y + (w+d+u^2*l-2*u*b-quad Q (y+u • z))) := by
    rw [polar, hdiff]
    linarith only [congrArg (fun a : ℝ => u*a) hpin]
  have hnon := mul_nonneg ht.le (add_nonneg
    (mul_nonneg (show 0 ≤ 1+u by linarith) htq) (sub_nonneg.mpr hdom))
  linarith only [hfactor, hnon, hmass, mul_nonneg (pow_nonneg hu.le 3) hl]

#print axioms polar
#print axioms trace_transfer
end ListComparison
