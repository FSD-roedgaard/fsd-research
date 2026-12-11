import Fiber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace C04Signed
open C01 C01Lift C04Fiber Finset
open scoped BigOperators

def form {I : Type} [Fintype I] (K : I → I → ℝ) (v : I → ℝ) :=
  ∑ i, ∑ j, K i j * (v i * v j)

/-- Every nonnegative mixture of signed rank-one kernels is positive semidefinite. -/
theorem spectral_psd {I U : Type} [Fintype I] [Fintype U]
    (h : U → ℝ) (hh : ∀ u, 0 ≤ h u) (chars : U → I → ℝ) (v : I → ℝ) :
    0 ≤ form (fun i j => ∑ u, h u * chars u i * chars u j) v := by
  classical
  have ww (u) : (∑ i, ∑ j, (h u * chars u i * chars u j) * (v i * v j)) =
      h u * (∑ i, chars u i * v i)^2 := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  have point (i) : (∑ j, ∑ u, (h u * chars u i * chars u j) * (v i * v j)) =
      ∑ u, ∑ j, (h u * chars u i * chars u j) * (v i * v j) := sum_comm
  unfold form
  simp only [sum_mul, point]
  rw [sum_comm]
  simp only [ww]
  exact sum_nonneg (fun u _ => mul_nonneg (hh u) (sq_nonneg _))

theorem raw_pair_abs {m k l} (u v : Cube m) {g h}
    (cg : Can (Aff (pairN m)) k g) (ch : Can (Aff (pairN m)) l h) :
    (2:ℝ)^(active m (addMask m u v)) *
      |∑ x, signR (bx (pairQ m u) g x) * signR (bx (pairQ m v) h x)| ≤
      (2:ℝ)^(pairN m) * 2^(k+l) := by
  let s := addMask m u v
  let f := bx (pairQ m s) (bx g h)
  obtain ⟨T,rr,out⟩ := canXor (affClosed _) cg ch
  obtain ⟨a,ha,hb⟩ := run_witness (affClosed _) rr (pairQ m s) out
  have ub := mul_le_mul_of_nonneg_left (pairFourier m s a ha) (by positivity : (0:ℤ) ≤ 2^(k+l))
  have ie : (2:ℤ)^(active m s) * |bias f| ≤ 2^(pairN m) * 2^(k+l) := by
    have hi := mul_le_mul_of_nonneg_left (hb.trans ub) (by positivity : (0:ℤ) ≤ 2^(active m s))
    calc
      _ ≤ _ := hi
      _ = ((2:ℤ)^(gap m s)*2^(active m s))*2^(k+l) := by ring
      _ = _ := by rw [←pow_add,pairCount]
  have eqn : bx (bx (pairQ m u) g) (bx (pairQ m v) h) = f := by rw [exchange,pair_xor]
  simp_rw [←signprod]
  change _ * |∑ x, signR (bx (bx (pairQ m u) g) (bx (pairQ m v) h) x)| ≤ _
  rw [eqn,signs_sum]
  exact_mod_cast ie

noncomputable def cap (m k : Nat) (u v : Cube m) : ℝ :=
  min 1 ((2:ℝ)^(2*k) / 2^(active m (addMask m u v)))

/-- A signed PSD mask kernel may test one fixed actual circuit family.
    This theorem quantifies directly over arbitrary physical caches and actual Budget semantics. -/
theorem physical {m k : Nat} (C : List (Wire (Cube (pairN m))))
    (on : ∀ u, Budget (withCache (Aff _) C) k (pairQ m u))
    (K : Cube m → Cube m → ℝ) (psd : ∀ v, 0 ≤ form K v) :
    form K (fun _ => 1) ≤ (2:ℝ)^C.length * (∑ u, ∑ v, |K u v| * cap m k u v) := by
  classical
  choose gate le ofn using on
  have specs : ∀ (z : Cube C.length) (u : Cube m),
    ∃ g, Can (Aff (pairN m)) (gate u) g ∧
      ∀ x, enc C x = z → g x = pairQ m u x :=
    fun z u => specialize C z (ofn u)
  choose g hg gw using specs
  let P := fun z u x => signR (bx (pairQ m u) (g z u) x)
  let N : ℝ := 2^(pairN m)
  have good (x) : form K (fun u => P (enc C x) u x) = form K (fun _ => 1) := by
    congr 1
    funext u
    simp [P,bx,gw (enc C x) u x rfl,signR,sgn]
  have point (x) : form K (fun _ => 1) ≤ ∑ z, form K (fun u => P z u x) := by
    rw [←good x]
    exact single_le_sum (fun i _ => psd (fun u => P i u x)) (mem_univ (enc C x))
  have pair (z : Cube C.length) (u v : Cube m) :
      |∑ x, P z u x * P z v x| ≤ N * cap m k u v := by
    rw [cap, mul_min_of_nonneg _ _ (show 0 ≤ N by dsimp [N]; positivity)]
    apply le_min
    · rw [mul_one]
      calc
        _ ≤ ∑ x, |P z u x * P z v x| := abs_sum_le_sum_abs _ _
        _ = N := by
          have a (j x) : |P z j x| = 1 := by
            dsimp only [P,signR]
            cases e : bx (pairQ m j) (g z j) x <;> norm_num [sgn]
          simp [abs_mul,a,N,cube_card]
    · have h := raw_pair_abs u v (hg z u) (hg z v)
      have h' : N*2^(gate u+gate v) ≤ N*2^(2*k) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [N]; positivity)
        exact pow_le_pow_right₀ (by norm_num) (by have h1:=le u; have h2:=le v; omega)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).2
      rw [mul_comm]
      exact h.trans h'
  have block (z : Cube C.length) :
      (∑ x, form K (fun u => P z u x)) ≤ N * ∑ u, ∑ v, |K u v| * cap m k u v := by
    unfold form
    rw [sum_comm]
    simp_rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun x v => K _ v * (P z _ x * P z v x))]
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    rw [←mul_sum]
    calc
      _ ≤ |K u v * ∑ x, P z u x * P z v x| := le_abs_self _
      _ ≤ |K u v| * (N * cap m k u v) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (pair z u v) (abs_nonneg _)
      _ = _ := by ring
  have agg := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_comm] at agg
  have up := agg.trans (sum_le_sum (s:=univ) (fun z _ => block z))
  simp only [sum_const,card_univ,nsmul_eq_mul,cube_card,Nat.cast_pow,Nat.cast_ofNat] at up
  apply (mul_le_mul_iff_of_pos_left (show 0 < N by dsimp [N]; positivity)).mp
  convert up using 1 <;> dsimp [N] <;> ring

#print axioms spectral_psd
#print axioms raw_pair_abs
#print axioms physical
end C04Signed
