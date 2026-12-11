import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Greedy doubling of covered sets and a Vandermonde length lift. -/
namespace C03Cover
open Finset BigOperators

section Greedy
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def survive (s : Finset G) (v : G) := s.filter (fun x => x+v ∈ s)

theorem survival_total (s : Finset G) :
    ∑ v, (survive s v).card = s.card^2 := by
  classical
  simp only [survive, Finset.card_filter]
  rw [Finset.sum_comm]
  have line (x : G) : (∑ v : G, if x+v ∈ s then 1 else 0 : ℕ) = s.card := by
    let e : G ≃ G := Equiv.addLeft x
    have h := e.sum_comp (fun y => if y ∈ s then (1 : ℕ) else 0)
    change (∑ v : G, if e v ∈ s then 1 else 0 : ℕ) = _
    rw [h]
    simp [Finset.sum_boole]
  simp_rw [line]
  simp [pow_two]

theorem best_translation (s : Finset G) :
    ∃v : G, Fintype.card G * (survive s v).card ≤ s.card^2 := by
  obtain ⟨v,_,hv⟩ := exists_min_image (univ : Finset G) (fun y => (survive s y).card) univ_nonempty
  refine ⟨v,?_⟩
  rw [← survival_total]
  calc
    _ = ∑ _y : G, (survive s v).card := by simp
    _ ≤ _ := sum_le_sum (fun y hy => hv y hy)

/-- Starting from the uncovered points, this recursion intersects all
    binary subset translates of the original uncovered set. -/
def holes (s : Finset G) : List G → Finset G
  | [] => s
  | v :: tail => survive (holes s tail) v

theorem greedy (s : Finset G) (b : Nat) :
    ∃ vs : List G, vs.length = b ∧
      (holes s vs).card * Fintype.card G^(2^b) ≤ Fintype.card G * s.card^(2^b) := by
  induction b with
  | zero => exact ⟨[],rfl,by simp [holes,Nat.mul_comm]⟩
  | succ b ih =>
    obtain ⟨vs,hvs,ih⟩ := ih
    obtain ⟨v,hv⟩ := best_translation (holes s vs)
    refine ⟨v::vs,by simp [hvs],?_⟩
    let N := Fintype.card G
    let H := (holes s vs).card
    let Y := (survive (holes s vs) v).card
    let p := 2^b
    change N * Y ≤ H^2 at hv
    change H * N^p ≤ N * s.card^p at ih
    change Y * N^(2^(b+1)) ≤ N * s.card^(2^(b+1))
    rw [pow_succ]
    change Y * N^(p*2) ≤ N * s.card^(p*2)
    apply Nat.le_of_mul_le_mul_left (c:=N) _ (by exact Fintype.card_pos (α:=G))
    calc
      N * (Y * N^(p*2)) = (N*Y) * (N^p)^2 := by rw [pow_mul]; ring
      _ ≤ H^2 * (N^p)^2 := Nat.mul_le_mul_right _ hv
      _ = (H * N^p)^2 := (mul_pow ..).symm
      _ ≤ (N * s.card^p)^2 := Nat.pow_le_pow_left ih _
      _ = N * (N * s.card^(p*2)) := by rw [pow_mul]; ring
end Greedy

section Lift
variable {I A K : Type} [AddCommMonoid A] [Field K] {k : Nat}

theorem pad (h : I → A) (u : A)
    (rep : ∃ s : Finset I, s.card ≤ k ∧ ∑ i ∈ s, h i = u) :
    ∃ p : Fin k ↪ (I ⊕ Fin k), ∑ j, Sum.elim h (fun _ => 0) (p j) = u := by
  classical
  obtain ⟨s,hs,hu⟩ := rep
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin k))) (n:=k-s.card) (by simp)
  let U := s.disjSum t
  have hU : Fintype.card U = k := by simp [U,ht]; omega
  let e : Fin k ≃ U := Fintype.equivOfCardEq (by simpa using hU.symm)
  let p : Fin k ↪ (I ⊕ Fin k) := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨p,?_⟩
  calc
    _ = ∑ j : U, Sum.elim h (fun _ => 0) j.val := e.sum_comp _
    _ = ∑ j ∈ U, Sum.elim h (fun _ => 0) j := U.sum_coe_sort _
    _ = u := by simp [U,Finset.sum_sumElim,hu]

/-- Every pair of a base syndrome and k field symbols is the sum of k
    distinct lifted columns. Base groups may be arbitrary additive monoids. -/
theorem lifted_syndrome (h : I → A) (loc : (I ⊕ Fin k) ↪ K)
    (rep : ∀ u : A, ∃ s : Finset I, s.card ≤ k ∧ ∑ i ∈ s, h i = u)
    (u : A) (y : Fin k → K) :
    ∃ p : Fin k ↪ ((I ⊕ Fin k) × K),
      (∑ i, Sum.elim h (fun _ => 0) (p i).1) = u ∧
      ∀ j : Fin k, (∑ i, (loc (p i).1)^(j:Nat) * (p i).2) = y j := by
  classical
  obtain ⟨p,hp⟩ := pad h u (rep u)
  let locations : Fin k → K := fun i => loc (p i)
  let M := (Matrix.vandermonde locations).transpose
  have det : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (loc.injective.comp p.injective)
  obtain ⟨coef,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr det.isUnit) y
  let lifted : Fin k ↪ ((I ⊕ Fin k) × K) := ⟨fun i => (p i,coef i), fun _ _ eq => p.injective (congrArg Prod.fst eq)⟩
  exact ⟨lifted,hp,fun j => congrFun hc j⟩
end Lift

#print axioms best_translation
#print axioms greedy
#print axioms pad
#print axioms lifted_syndrome
end C03Cover
