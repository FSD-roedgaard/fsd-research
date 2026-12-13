import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FSDV07.Boolean
/-- Here a,b,c stand for tr S^2, tr SY, tr Y^2. The premises are trace relations,
not an implicit assumption of commutativity. -/
theorem traceComparison {q z a b c L D R : ℝ}
    (hz : q*(1-2*z)=z^2) (hq : z^2 ≤ q)
    (hl : 0 ≤ L) (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hid : a-3*b+2*c = D-L+2*R) :
    q*((q-1)*a+2*b-2*L) ≤
       (q-z)^2*a+4*z*(q-z)*b+4*z^2*c := by
  have hh : (q-z)^2*a+4*z*(q-z)*b+4*z^2*c -
        q*((q-1)*a+2*b-2*L) =
        2*z^2*(D+2*R) + 2*(q-z^2)*L := by
    have h1 := congrArg (fun t : ℝ => t*(a-2*b)) hz
    have h2 := congrArg (fun t : ℝ => 2*z^2*t) hid
    dsimp only at h1 h2
    linarith only [h1,h2]
  have h3 : 0 ≤ 2*z^2*(D+2*R) :=
    mul_nonneg (by nlinarith [sq_nonneg z]) (by linarith)
  have h4 : 0 ≤ 2*(q-z^2)*L := mul_nonneg (by linarith) hl
  linarith only [hh,h3,h4]

theorem errorFromBias {g z q m y a b r : ℝ}
    (hz : 0 < z) (hg : g=z*(1+g)) (hgr : r*g=q+z)
    (hb : b = r*m - 2*a) (hscore : g*b ≤ (q-z)*m + 2*z*y) :
    m-y ≤ (1+g)*a := by
  apply le_of_mul_le_mul_left _ hz
  nlinarith only [congrArg (fun t : ℝ => t*a) hg,
    congrArg (fun t : ℝ => t*m) hgr, congrArg (fun t : ℝ => g*t) hb, hscore]

#print axioms traceComparison
#print axioms errorFromBias
end FSDV07.Boolean
