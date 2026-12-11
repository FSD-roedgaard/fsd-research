import Fiber
import CircuitEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace C04Tensor
open C01 C02Compression C02CircuitEnergy Real

def E {n : ℕ} (s t : Cube n → Bool) : ℤ :=
  total n (fun i => bit (s i)*total n (fun j => bit (t j)*(2:ℤ)^(n-hamming n i j)))

def slice {n : ℕ} (s : Cube (n+1) → Bool) (b : Bool) : Cube n → Bool := fun x => s (b,x)

theorem splitE (n : ℕ) (s t : Cube (n+1) → Bool) :
    E s t = 2*E (slice s false) (slice t false) + E (slice s false) (slice t true) +
      E (slice s true) (slice t false) + 2*E (slice s true) (slice t true) := by
  have dist (x y : Cube n) : hamming n x y≤n := (dis n x y).2
  have same (x y : Cube n) : n+1-hamming n x y = n-hamming n x y+1 := by have := dist x y;omega
  have diff (x y : Cube n) : n+1-(1+hamming n x y) = n-hamming n x y := by omega
  simp only [E, slice,total,hamming,Bool.false_xor,Bool.true_xor,Bool.not_false,
    Bool.not_true,show (false == false)=true by decide,show (false == true)=false by decide,
    show (true == false)=false by decide,show (true == true)=true by decide,
    Bool.false_eq_true,if_true,if_false,zero_add,same,diff,pow_succ]
  have aa (a b : ℤ) : a*(b*2)=2*(a*b) := by ring
  have bb (a b : ℤ) : a*(2*b)=2*(a*b) := by ring
  simp_rw [aa, total_smul, mul_add, total_add, bb, total_smul]
  ring

theorem size_nonnegative {n : ℕ} (s : Cube n → Bool) : 0 ≤ size s :=
  nonneg (fun x => by cases s x <;> simp [bit])

theorem size_split {n : ℕ} (s : Cube (n+1) → Bool) :
    size s = size (slice s false) + size (slice s true) := rfl

def Local (θ U : ℝ) : Prop :=
  ∀ x y : ℝ, 0≤x → 0≤y →
  (x^θ)^2+x^θ*y^θ+(y^θ)^2 ≤ U*((x+y)^θ)^2

theorem local_mixed {θ U : ℝ} (hu : 0≤U) (localQ : Local θ U)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    2*a^θ*c^θ+a^θ*d^θ+b^θ*c^θ+2*b^θ*d^θ ≤
      2*U*((a+b)^θ)*((c+d)^θ) := by
  let x := a^θ; let y := b^θ; let z := c^θ; let w := d^θ
  let t := (a+b)^θ; let u := (c+d)^θ
  have h1 : x^2+x*y+y^2 ≤ U*t^2 := localQ a b ha hb
  have h2 : z^2+z*w+w^2 ≤ U*u^2 := localQ c d hc hd
  have xy : 0≤x*y := mul_nonneg (rpow_nonneg ha _) (rpow_nonneg hb _)
  have zw : 0≤z*w := mul_nonneg (rpow_nonneg hc _) (rpow_nonneg hd _)
  have h3 := mul_le_mul h1 h2 (by nlinarith only [sq_nonneg z,zw,sq_nonneg w])
    (mul_nonneg hu (sq_nonneg t))
  have h4 : (2*x*z+x*w+y*z+2*y*w)^2 ≤ (2*U*t*u)^2 := by
    nlinarith only [h3,sq_nonneg (x*w-y*z)]
  have rr : 0≤2*U*t*u := by
    exact mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg (add_nonneg ha hb) θ))
      (rpow_nonneg (add_nonneg hc hd) θ)
  exact (le_of_sq_le_sq h4 rr)

theorem tensor {θ U : ℝ} (hp : 0<θ) (hu : 0≤U) (localQ : Local θ U)
    (n : ℕ) (s t : Cube n → Bool) :
    (E s t : ℝ) ≤ (2*U)^n*(size s : ℝ)^θ*(size t : ℝ)^θ := by
  induction n with
  | zero =>
    cases hs : s () <;> cases ht : t () <;> simp [E,size,total,hamming,hs,ht,bit,zero_rpow hp.ne']
  | succ n ih =>
    let a : ℝ := size (slice s false); let b : ℝ := size (slice s true)
    let c : ℝ := size (slice t false); let d : ℝ := size (slice t true)
    have loc := local_mixed hu localQ a b c d
      (by dsimp [a];exact_mod_cast size_nonnegative (slice s false))
      (by dsimp [b];exact_mod_cast size_nonnegative (slice s true))
      (by dsimp [c];exact_mod_cast size_nonnegative (slice t false))
      (by dsimp [d];exact_mod_cast size_nonnegative (slice t true))
    rw [splitE,size_split s,size_split t,pow_succ]
    push_cast
    have p0 : 0 ≤ (2*U)^n := by positivity
    have h := mul_le_mul_of_nonneg_left loc p0
    dsimp [a,b,c,d] at h
    nlinarith only [h,ih (slice s false) (slice t false),ih (slice s false) (slice t true),
      ih (slice s true) (slice t false),ih (slice s true) (slice t true)]

/-- Finite operational reduction of the sparse converse to a single two-symbol
    real inequality. All query circuits and the common physical bank are quantified. -/
theorem physical {m k : ℕ} (C : List (Wire (Cube (pairN m))))
    (cheap : ∀ w, Can (withCache (Aff _) C) k (pairQ m w))
    {θ U : ℝ} (hp : 0<θ) (hu : 0≤U) (localQ : Local θ U) :
    ∃ M : ℤ, (2:ℤ)^m ≤ 2^C.length*M ∧ (M:ℝ)^2 ≤ (2:ℝ)^(2*k)*U^m*((M:ℝ)^θ)^2 := by
  obtain ⟨s,sz,en⟩ := physical_high_energy C cheap
  refine ⟨size s,sz,?_⟩
  have h : (2:ℝ)^m*(size s : ℝ)^2≤(2:ℝ)^(2*k)*(E s s : ℝ) := by exact_mod_cast en
  have ht := mul_le_mul_of_nonneg_left (tensor hp hu localQ m s s) (by positivity : (0:ℝ)≤2^(2*k))
  have all := h.trans ht
  apply (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ)<2^m)).mp
  convert all using 1
  rw [mul_pow];ring

#print axioms tensor
#print axioms physical
end C04Tensor
