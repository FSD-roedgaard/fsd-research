/-
Spectral estimate for the local survival budget.
Uses only Std and explicit ordered scalar laws. Diagonalization and the
operator inputs in the selected eigenbasis are assumed, not derived.
-/
import Std

namespace Rounding.Spectral

class Scalar (S : Type) [OfNat S 0] [OfNat S 1] [Add S] [Sub S] [Mul S] [LE S] :
    Prop where
  refl : ∀ x : S, x ≤ x
  trans : ∀ {x y z : S}, x ≤ y → y ≤ z → x ≤ z
  compare : ∀ x y : S, x ≤ y ∨ y ≤ x
  mono : ∀ {a b c d : S}, a ≤ b → c ≤ d → a+c ≤ b+d
  mulLe : ∀ {a b c : S}, 0 ≤ a → b ≤ c → a*b ≤ a*c
  subP : ∀ {a b : S}, b ≤ a → 0 ≤ a-b
  subZero : (0:S)-0 = 0
  telescope : ∀ a b c : S, (a-b)+(b-c) = a-c
  addDiff : ∀ a b c e : S, (a-b)+(c-e) = (a+c)-(b+e)
  mulA : ∀ a b c : S, a*b*c = a*(b*c)
  mulC : ∀ a b : S, a*b = b*a
  mulOne : ∀ a : S, a*1 = a
  mulZero : ∀ a : S, a*0 = 0
  mulAdd : ∀ a b c : S, a*(b+c) = a*b+a*c
  mulSub : ∀ a b c : S, a*(b-c) = a*b-a*c

variable {S : Type} [OfNat S 0] [OfNat S 1] [Add S] [Sub S] [Mul S] [LE S] [Scalar S]
open Scalar
local instance : Std.Associative (α := S) (·*·) := ⟨mulA⟩
local instance : Std.Commutative (α := S) (·*·) := ⟨mulC⟩

theorem nonneg {x y : S} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x*y := by
  have h := mulLe hx hy
  rwa [mulZero] at h

theorem rightMul {a b c : S} (h : a ≤ b) (p : 0 ≤ c) : a*c ≤ b*c := by
  rw [mulC a, mulC b]
  exact mulLe p h

theorem addMul (x y z : S) : (x+y)*z = x*z+y*z := by
  rw [mulC, mulAdd, mulC z x, mulC z y]

theorem subMul (x y z : S) : (x-y)*z = x*z-y*z := by
  rw [mulC, mulSub, mulC z x, mulC z y]

theorem oneMul (a : S) : 1*a = a := by rw [mulC, mulOne]

/-- Interpolates r ≤ a and r ≤ t²a without taking a square root. -/
theorem interpolate {r a t : S} (a0 : 0 ≤ a) (t0 : 0 ≤ t)
    (h : r ≤ a) (h2 : r ≤ t*t*a) : r ≤ t*a := by
  rcases Scalar.compare t (1:S) with le|ge
  · have b := mulLe t0 le
    rw [mulOne] at b
    exact trans h2 (rightMul b a0)
  · have b := rightMul ge a0
    rw [oneMul] at b
    exact trans h b

theorem factor (k : S) : (1-k)*(1+k) = 1-k*k := by
  rw [mulAdd, mulOne, subMul, oneMul, telescope]

/-- The variables r,a are the diagonal entries of R,A. The eigenvalue
    k of K has k²a equal to the corresponding diagonal entry of S.
    r ≤ (dk)² a comes from the flat output replacement. -/
theorem localStep {d r k a : S} (d0 : 0 ≤ d) (r0 : 0 ≤ r)
    (k0 : 0 ≤ k) (k1 : k ≤ 1) (ha : r ≤ a) (hd : r ≤ d*k*(d*k)*a) :
    (d+1)*(r-k*r) ≤ d*(a-k*k*a) := by
  have u := interpolate (trans r0 ha) (nonneg d0 k0) ha hd
  have b : (d+1)*r ≤ d*((1+k)*a) := by
    rw [addMul, oneMul, addMul, oneMul, mulAdd, ← mulA d k]
    exact mono (mulLe d0 ha) u
  have c := mulLe (subP k1) b
  have l : (1-k)*((d+1)*r) = (d+1)*(r-k*r) := by
    rw [show r-k*r = (1-k)*r by rw [subMul, oneMul]]
    ac_rfl
  have h : (1-k)*(d*((1+k)*a)) = d*(a-k*k*a) := by
    rw [show a-k*k*a = ((1-k)*(1+k))*a by rw [factor, subMul, oneMul]]
    ac_rfl
  rwa [l, h] at c

/-- k varies across rows. Each of a and r is an expectation, not
    an eigenvalue of the corresponding operator. -/
structure Row (S : Type) [OfNat S 0] [OfNat S 1] [Mul S] [LE S] (d : S) where
  k : S
  r : S
  a : S
  k0 : 0 ≤ k
  k1 : k ≤ 1
  r0 : 0 ≤ r
  ha : r ≤ a
  hd : r ≤ d*k*(d*k)*a

variable {d : S}

def tr (f : Row S d → S) : List (Row S d) → S
  | [] => 0
  | x :: t => f x + tr f t

theorem rowSum (d0 : 0 ≤ d) (t : List (Row S d)) :
    (d+1)*(tr Row.r t - tr (fun x => x.k*x.r) t) ≤
    d*(tr Row.a t - tr (fun x => x.k*x.k*x.a) t) := by
  induction t with
  | nil =>
    simp only [tr, subZero, mulZero]
    exact refl _
  | cons x t ih =>
    have h := mono (localStep d0 x.r0 x.k0 x.k1 x.ha x.hd) ih
    simp only [tr]
    rw [← addDiff, ← addDiff, mulAdd, mulAdd d]
    exact h

/-- Tr S = Tr R. Tr A - Tr R is the defect, while the surviving
    dilated mass is Tr(KR), which can exceed Tr(KRK). -/
theorem traceBound (d0 : 0 ≤ d) (t : List (Row S d))
    (equalTrace : tr (fun x => x.k*x.k*x.a) t = tr Row.r t) :
    (d+1)*(tr Row.r t - tr (fun x => x.k*x.r) t) ≤
    d*(tr Row.a t - tr Row.r t) := by
  have h := rowSum d0 t
  rwa [equalTrace] at h

theorem retained (t : List (Row S d)) :
    tr (fun x => x.k*x.k*x.r) t ≤ tr (fun x => x.k*x.r) t ∧
    tr (fun x => x.k*x.r) t ≤ tr Row.r t := by
  induction t with
  | nil => exact ⟨refl _, refl _⟩
  | cons x t ih =>
    have l := mulLe x.k0 x.k1
    have h := rightMul x.k1 x.r0
    rw [mulOne] at l
    rw [oneMul] at h
    exact ⟨mono (rightMul l x.r0) ih.1, mono h ih.2⟩

theorem slackBudget (t : List (Row S d))
    (equalTrace : tr (fun x => x.k*x.k*x.a) t = tr Row.r t)
    (subtract : ∀ {x y z : S}, x ≤ y → x-z ≤ y-z) :
    tr (fun x => x.k*x.r) t - tr (fun x => x.k*x.k*x.r) t ≤
    tr (fun x => x.k*x.k*x.a) t - tr (fun x => x.k*x.k*x.r) t := by
  rw [equalTrace]
  exact subtract (retained t).2

end Rounding.Spectral

#print axioms Rounding.Spectral.nonneg
#print axioms Rounding.Spectral.rightMul
#print axioms Rounding.Spectral.addMul
#print axioms Rounding.Spectral.subMul
#print axioms Rounding.Spectral.oneMul
#print axioms Rounding.Spectral.interpolate
#print axioms Rounding.Spectral.factor
#print axioms Rounding.Spectral.localStep
#print axioms Rounding.Spectral.rowSum
#print axioms Rounding.Spectral.traceBound
#print axioms Rounding.Spectral.retained
#print axioms Rounding.Spectral.slackBudget
