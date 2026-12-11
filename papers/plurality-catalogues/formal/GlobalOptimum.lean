import DenseAttainment
import ExactRecognition
import Mathlib.Data.Fintype.EquivFin

namespace BinaryRecognition
open Finset Verification
open scoped BigOperators
noncomputable section

def closedOptimum (n : ℕ) : ℝ :=
  2*(n:ℝ)*(n-1)/(3*((n*n/4 : ℕ) : ℝ))

theorem scale_identity {n m : ℕ} (hn : 3 ≤ n)
    (size : n = 2*m ∨ n+1 = 2*m) : closedOptimum n = 8*scale m/3 := by
  obtain _|a := m
  · rcases size with hs|hs <;> omega
  have ha : 0 < a := by rcases size with hs|hs <;> omega
  rcases size with ev|od
  · subst n
    have hdiv : (2*(a+1))*(2*(a+1))/4 = (a+1)*(a+1) := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    simp only [closedOptimum,hdiv,scale,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_succ]
    field_simp <;> ring
  · have h : n=2*a+1 := by omega
    subst n
    have hdiv : (2*a+1)*(2*a+1)/4 = a*(a+1) := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    have hapos : (0:ℝ) < a := by exact_mod_cast ha
    simp only [closedOptimum,hdiv,scale,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_succ]
    field_simp <;> ring

variable {L I : Type*} [Fintype L] [Nonempty L] [Fintype I]

/-- The explicit dense design, with one optional deleted label, attains the
lower bound for the real Bayes-risk objective on every finite alphabet n≥3.
The other half is universal over all normalized binary catalogues. -/
theorem binary_minimax (hn : 3 ≤ Fintype.card L) :
    (∃ (w : Finset (Fin (2*((Fintype.card L+1)/2))) → ℝ)
      (q : Finset (Fin (2*((Fintype.card L+1)/2))) → L → Bool),
      (∀ A, 0 ≤ w A) ∧ (∑ A, w A = 1) ∧
        ∀ (p : L → Unit → ℝ), (∀ l x, 0 ≤ p l x) →
          targetRisk p ≤ closedOptimum (Fintype.card L)*auditRisk w (questionLoss q) p) ∧
    (∀ (w : I → ℝ) (q : I → L → Bool) (C : ℝ), 0 ≤ C →
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (∀ (p : L → Unit → ℝ), (∀ l x, 0 ≤ p l x) →
        targetRisk p ≤ C*auditRisk w (questionLoss q) p) →
      closedOptimum (Fintype.card L) ≤ C) := by
  classical
  let m := (Fintype.card L+1)/2
  have size : Fintype.card L = 2*m ∨ Fintype.card L+1 = 2*m := by dsimp [m]; omega
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hsz : Fintype.card L ≤ 2*m := by rcases size with h|h <;> omega
  have ident := scale_identity hn size
  have mpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have scl : 0 ≤ scale m := by
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    unfold scale
    exact div_nonneg (by linarith) (by linarith)
  constructor
  · let emb : L ↪ Fin (2*m) := (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb hsz)
    let w : Finset (Fin (2*m)) → ℝ := denseWeight m
    let q (A : Finset (Fin (2*m))) (l : L) := denseQuestion A (emb l)
    refine ⟨w,q,denseNonnegative m, denseTotal m (by simp; dsimp [m]; omega), ?_⟩
    rw [ident]
    apply (bayes_iff_lists w (denseNonnegative m) q _ (div_nonneg (mul_nonneg (by norm_num) scl) (by norm_num))).mpr
    intro S hk
    have h := restrictedAt emb (8*scale m) w denseQuestion
      (denseEvenAttains m hm (Fintype.card_fin _)) S hk
    change 3*((S.card:ℝ)-1) ≤ 8*scale m*mean w (fun A => (minority S (q A):ℝ)) at h
    linarith
  · intro w q C hc hw ht valid
    rw [ident]
    exact global_lower_bound hn (by omega) size (scale m) rfl w hw ht q C hc valid

#print axioms scale_identity
#print axioms binary_minimax
end
end BinaryRecognition
