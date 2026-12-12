/-
Scalar consequences of the all-coordinate covariance argument.
Lean 4.19.0, Mathlib v4.19.0.
This file treats g, λ, B and the other aggregated estimates as real
quantities subject to stated inequalities. The matrix, Fourier and
operational derivations of these hypotheses are outside this file.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace FSDV06.Gap

private theorem splitRoot {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x+y) ≤ √x + √y := by
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt (add_nonneg hx hy),
    Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem scaledRoot {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x*(y+x)) ≤ √(x*y)+x := by
  rw [mul_add]
  have h := splitRoot (mul_nonneg hx hy) (mul_nonneg hx hx)
  rw [Real.sqrt_mul_self hx] at h
  exact h

/-- Scalar closure of the weighted fourth moment estimates. -/
theorem aggregate {U B K D : ℝ} (hD : 0 ≤ D)
    (hK : K ≤ 2*U+100*√D)
    (hB : B^2 ≤ 12*√D*K+12*D)
    (hU : U^2 ≤ U^2/2+B^2+3*√D*U+1632*D) :
    U ≤ 120*√D ∧ B ≤ 77*√D := by
  have hd := Real.sqrt_nonneg D
  have hs := Real.sq_sqrt hD
  have hk := mul_le_mul_of_nonneg_left hK hd
  have hb : B^2 ≤ 24*√D*U + 1212*D := by nlinarith only [hB, hk, hs]
  have hu : U^2 ≤ 54*√D*U + 5688*D := by nlinarith only [hU, hb]
  have hu' : U ≤ 120*√D := by
    by_contra! h
    have ht := mul_pos (sub_pos.mpr h) (show 0 < U+66*√D by linarith)
    nlinarith only [ht, hu, hs, hD]
  exact ⟨hu', by nlinarith only [hb, mul_le_mul_of_nonneg_left hu' hd, hs, hd, hD]⟩

/-- The scalar form of the original, unweighted final cancellation. -/
theorem fair {r E V D S B : ℝ} (hr : 1 ≤ r) (hE : 0 ≤ E)
    (hV : E ≤ V) (hD : 0 ≤ D) (hS : D = 2*S-E) (hB : B ≤ 77*√D)
    (hpair : 2*V ≤ 32*√(D*(V+D)) + 60*D+B*√(r*V)) :
    (3136*r+1)*E ≤ 6272*r*S := by
  have hv := hE.trans hV
  have hrd : D ≤ D*r := by nlinarith [mul_nonneg hD (sub_nonneg.mpr hr)]
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrd hv)
  have hbp := mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg (r*V))
  rw [mul_assoc, ← Real.sqrt_mul hD, ← mul_assoc] at hbp
  have hp : 2*V ≤ 109*√(D*r*V)+92*D := by
    linarith only [hbp, hpair, hs, scaledRoot hD hv]
  have hfinal : V ≤ 3136*(D*r) := by
    by_contra! h
    have hpv : 0 < V := by linarith
    have hc := mul_lt_mul_of_pos_right h hpv
    have hc' := Real.sq_sqrt (mul_nonneg (hD.trans hrd) hv)
    have hh : 56*√(D*r*V) < V := by nlinarith only [hc, hc', hpv, Real.sqrt_nonneg (D*r*V)]
    linarith only [hp, hh, h, hrd, hD]
  nlinarith only [hV, hfinal, congrArg (fun a : ℝ => a*r) hS]

/-- Directionwise cancellation, followed by a small/large deficit split. -/
theorem vector {E V D S B P Q : ℝ} (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hS : D = 2*S-E) (hB : B ≤ 77*√D)
    (hVE : V ≤ E+D) (hQ : 0 ≤ Q) (hprior : Q^2 ≤ E*S)
    (hbits : 4*Q ≤ P + 2*D)
    (hpair : P ≤ 32*√(D*(V+D)) + 60*D+B*√V) :
    Q^2 ≤ 900*E*D ∧ E ≤ S+√(S^2-Q^2/900) := by
  have hbp := mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg V)
  rw [mul_assoc, ← Real.sqrt_mul hD] at hbp
  have hroot := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVE hD)).trans
    (scaledRoot hD hE)
  have hroot' : √(D*(V+D)) ≤ √(D*E) + (23/16)*D := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_right hVE D) hD)
    have h2 : √(D*((E+D)+D)) ≤ √(D*E) + (23/16)*D := by
      have ha := Real.sq_sqrt (mul_nonneg hD (add_nonneg (add_nonneg hE hD) hD))
      have hb := Real.sq_sqrt (mul_nonneg hD hE)
      nlinarith only [ha, hb, hD, Real.sqrt_nonneg (D*E), sq_nonneg D,
         mul_nonneg hD (Real.sqrt_nonneg (D*E))]
    exact h1.trans h2
  have hcorr : 4*Q ≤ 109*√(D*E) + 185*D := by
    linarith only [hbits, hpair, hbp, hroot, hroot']
  have hq : Q^2 ≤ 900*E*D := by
    by_cases h : 400*D ≤ E
    · have hd : 20*D ≤ √(D*E) := by
        nlinarith only [mul_le_mul_of_nonneg_left h hD,
          Real.sqrt_nonneg (D*E), Real.sq_sqrt (mul_nonneg hD hE)]
      have hq' : Q ≤ 30*√(D*E) := by linarith only [hd,hcorr,hD]
      nlinarith only [mul_self_le_mul_self hQ hq',Real.sq_sqrt (mul_nonneg hD hE)]
    · have hs : S ≤ 900*D := by linarith
      nlinarith only [hprior,mul_le_mul_of_nonneg_left hs hE]
  have hquad : (E-S)^2 ≤ S^2-Q^2/900 := by
    nlinarith only [hq,congrArg (fun a : ℝ => E*a) hS]
  have hnn := le_trans (sq_nonneg _) hquad
  exact ⟨hq,by nlinarith only [hquad,Real.sq_sqrt hnn,Real.sqrt_nonneg (S^2-Q^2/900)]⟩

#print axioms aggregate
#print axioms fair
#print axioms vector
end FSDV06.Gap
