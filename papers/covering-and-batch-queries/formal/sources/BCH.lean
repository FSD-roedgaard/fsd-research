import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

namespace C01BCH
open BigOperators

section Distance
variable {K : Type} [Field K] [CharP K 2]
def moment {w : Nat} (a : Fin w → K) (j : Nat) := ∑ i, a i ^ j

theorem doubled {w : Nat} (a : Fin w → K) (j : Nat) :
    moment a (2*j) = (moment a j)^2 := by
  unfold moment
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_mul]
  congr 1
  omega

theorem all_powers {w k : Nat} (a : Fin w → K)
    (odd_checks : ∀ j : Fin k, moment a (2*j.val+1) = 0) :
    ∀ n : Nat, 0 < n → n ≤ 2*k → moment a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hp hbound
    by_cases ev : n % 2 = 0
    · have E : n = 2*(n/2) := by omega
      conv_lhs => rw [E]
      rw [doubled, ih (n/2) (by omega) (by omega) (by omega)]
      norm_num
    · calc
        moment a n = moment a (2*(n/2)+1) := congrArg _ (by omega)
        _ = 0 := odd_checks ⟨n/2, by omega⟩

theorem odd_checks_distance {w k : Nat} (a : Fin w → K)
    (hw : 0 < w) (hpos : ∀ i, a i ≠ 0) (hinj : Function.Injective a)
    (checks : ∀ j : Fin k, moment a (2*j.val+1) = 0) : 2*k < w := by
  by_contra! hsmall
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := a) hinj (by
    intro j
    simp_rw [mul_comm (a _) (_ ^ _), ← pow_succ]
    exact all_powers a checks (j.val+1) (by omega) (by omega))
  exact hpos ⟨0,hw⟩ (congrFun h ⟨0,hw⟩)
def syndrome {m k : Nat} (a : Fin m → K) (x : Fin m → Bool) (j : Fin k) : K :=
  ∑ i, if x i then a i^(2*j.val+1) else 0

theorem equal_syndrome_distance {m k : Nat} (a : Fin m → K)
    (nz : ∀ i, a i ≠ 0) (inj : Function.Injective a)
    (x y : Fin m → Bool) (hne : x ≠ y)
    (eq : @syndrome _ _ m k a x = syndrome a y) :
    2*k < (Finset.univ.filter (fun i => x i ≠ y i)).card := by
  classical
  let S := Finset.univ.filter (fun i => x i ≠ y i)
  let e := S.equivFin.symm
  have hp : 0 < S.card := by
    apply Finset.card_pos.mpr
    by_contra! h
    apply hne
    funext i
    by_contra! hi
    exact h ⟨i, by simp [S,hi]⟩
  apply odd_checks_distance (fun i => a (e i).val) hp (fun i => nz _)
      (inj.comp (Subtype.val_injective.comp e.injective))
  intro j
  unfold moment
  calc
    ∑ i, a (e i).val^(2*j.val+1) = ∑ u : S, a u.val^(2*j.val+1) :=
      e.sum_comp (fun u => a u.val^(2*j.val+1))
    _ = ∑ u ∈ S, a u ^ (2*j.val+1) := S.sum_coe_sort (fun u => a u^(2*j.val+1))
    _ = syndrome a x j + syndrome a y j := by
      unfold syndrome
      rw [← Finset.sum_add_distrib]
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      cases ex : x i <;> cases ey : y i <;> simp [CharTwo.add_self_eq_zero]
    _ = 0 := by rw [congrFun eq j, CharTwo.add_self_eq_zero]
end Distance

theorem large_fiber {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B]
    (f : A → B) : ∃ t : B,
    Fintype.card A ≤ Fintype.card B * (Finset.univ.filter (fun a => f a = t)).card := by
  classical
  let n := fun t : B => (Finset.univ.filter (fun x => f x = t)).card
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  refine ⟨t,?_⟩
  calc
    Fintype.card A = ∑ u, n u :=
      Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := f)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _u : B, n t := Finset.sum_le_sum (fun i hi => ht i hi)
    _ = _ := by simp [n]

/-- A binary code (a common-syndrome coset) of the required size and distance. -/
theorem packing {m k s : Nat} (hs : s ≠ 0) (hm : m < 2^s) :
    ∃ D : Finset (Fin m → Bool), 2^m ≤ 2^(k*s)*D.card ∧
      ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
        2*k < (Finset.univ.filter (fun i => x i ≠ y i)).card := by
  classical
  let K := GaloisField 2 s
  letI : Fintype K := Fintype.ofFinite K
  have size : Fintype.card K = 2^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 s hs
  have units : m ≤ Fintype.card Kˣ := by rw [Fintype.card_units, size]; omega
  let e : Fin m ↪ Kˣ :=
    (Fin.castLEEmb units).trans (Fintype.equivFin Kˣ).symm.toEmbedding
  let a : Fin m → K := fun i => (e i).val
  let f : (Fin m → Bool) → Fin k → K := syndrome a
  obtain ⟨t,ht⟩ := large_fiber f
  refine ⟨Finset.univ.filter (fun x => f x = t), ?_, ?_⟩
  · simpa [Fintype.card_fun, size, ← pow_mul, Nat.mul_comm k s] using ht
  · intro x hx y hy hne
    apply equal_syndrome_distance a (fun i => (e i).ne_zero) (fun _ _ h => e.injective (Units.ext h)) x y hne
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm

#print axioms odd_checks_distance
#print axioms equal_syndrome_distance
#print axioms packing
end C01BCH
