import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


namespace BinaryRecognition
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def mean (w f : I → ℝ) : ℝ := ∑ i, w i * f i

lemma scalar (w f : I → ℝ) (a : ℝ) :
    mean w (fun i => a * f i) = a * mean w f := by
  unfold mean
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma plus (w f g : I → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp [mean, mul_add, sum_add_distrib]

lemma constant (w : I → ℝ) (hw : ∑ i, w i = 1) (a : ℝ) :
    mean w (fun _ => a) = a := by
  simp [mean, ← sum_mul, hw]

lemma monotoneMean {w f g : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    mean w f ≤ mean w g := by
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

lemma envelope {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (u : I → ℕ) (k : ℕ) (hm : mean w (fun i => (u i : ℝ)^2) = k)
    (a b c : ℝ) (h : ∀ i, a * (u i : ℝ) ≤ b * (u i : ℝ)^2 + c) :
    a * mean w (fun i => (u i : ℝ)) ≤ b * k + c := by
  have he := monotoneMean hw h
  simpa only [plus, scalar, constant _ ht, hm] using he

def four (u : ℕ) : ℝ := if u = 4 then 1 else 0
def six (u : ℕ) : ℝ := if u = 0 ∨ u = 6 then 1 else 0

lemma eventIdentity {w : I → ℝ} (ht : ∑ i, w i = 1)
    (u : I → ℕ) (k : ℕ) (hm : mean w (fun i => (u i : ℝ)^2) = k)
    (f : ℕ → ℝ) (a b c : ℝ)
    (h : ∀ i, a * (u i : ℝ) + b * f (u i) = (u i : ℝ)^2 + c) :
    a * mean w (fun i => (u i : ℝ)) + b * mean w (fun i => f (u i)) = k + c := by
  have he := congrArg (mean w) (funext h)
  simpa only [plus, scalar, constant _ ht, hm] using he

theorem localMomentIff {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (k : ℕ) (hk : 2 ≤ k) (u : I → ℕ)
    (hr : ∀ i, u i ≤ k) (hp : ∀ i, u i % 2 = k % 2)
    (hm : mean w (fun i => (u i : ℝ)^2) = k) :
    (4 * mean w (fun i => (u i : ℝ)) ≤ k + 3) ↔
    ((k = 4 → 1 ≤ 16 * mean w (fun i => four (u i))) ∧
     (k = 6 → 1 ≤ 16 * mean w (fun i => six (u i)))) := by
  by_cases h4 : k = 4
  · subst k
    have id4 := eventIdentity ht u 4 hm four 2 8 0 (by
      intro i
      have ha := hr i
      have hb := hp i
      rcases (show u i = 0 ∨ u i = 2 ∨ u i = 4 by omega) with e | e | e <;> norm_num [four,e])
    norm_num at id4 ⊢
    constructor <;> intro hh <;> linarith
  by_cases h6 : k = 6
  · subst k
    have id6 := eventIdentity ht u 6 hm six 6 8 8 (by
      intro i
      have ha := hr i
      have hb := hp i
      rcases (show u i = 0 ∨ u i = 2 ∨ u i = 4 ∨ u i = 6 by omega) with e | e | e | e <;> norm_num [six,e])
    norm_num at id6 ⊢
    constructor <;> intro hh <;> linarith
  simp only [h4, h6, false_implies, and_self, iff_true]
  by_cases large : 9 ≤ k
  · have H := envelope hw ht u k hm 6 1 9 (by
      intro i
      nlinarith [sq_nonneg ((u i : ℝ) - 3)])
    have K : (9:ℝ) ≤ k := by exact_mod_cast large
    linarith
  by_cases odd : k % 2 = 1
  · have H := envelope hw ht u k hm 4 1 3 (by
      intro i
      have p := hp i
      rcases (show u i = 1 ∨ 3 ≤ u i by omega) with h | h
      · norm_num [h]
      · have hr' : (3:ℝ) ≤ u i := by exact_mod_cast h
        nlinarith [mul_nonneg (show 0 ≤ (u i : ℝ) - 1 by linarith) (show 0 ≤ (u i : ℝ) - 3 by linarith)])
    linarith
  rcases (show k = 2 ∨ k = 8 by omega) with e | e
  · subst k
    have H := envelope hw ht u 2 hm 2 1 0 (by
      intro i
      have ha := hr i
      have hb := hp i
      rcases (show u i = 0 ∨ u i = 2 by omega) with e | e <;> norm_num [e])
    norm_num at H ⊢
    linarith
  · subst k
    have H := envelope hw ht u 8 hm 6 1 8 (by
      intro i
      have ha := hr i
      have hb := hp i
      rcases (show u i = 0 ∨ u i = 2 ∨ u i = 4 ∨ u i = 6 ∨ u i = 8 by omega) with e | e | e | e | e <;> norm_num [e])
    norm_num at H ⊢
    linarith

lemma outsideFour {L : Type*} [Fintype L] (hcard : 5 ≤ Fintype.card L)
    (a b c d : L) : ∃ i : L, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  classical
  have card4 : ({a,b,c,d} : Finset L).card ≤ 4 := by
    have h1 := card_insert_le a ({b,c,d} : Finset L)
    have h2 := card_insert_le b ({c,d} : Finset L)
    have h3 := card_insert_le c ({d} : Finset L)
    simp only [card_singleton] at h3
    omega
  obtain ⟨i, _, h⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({a,b,c,d} : Finset L).card < (univ : Finset L).card by
      rw [card_univ]; omega)
  exact ⟨i, by simpa only [mem_insert, mem_singleton, not_or] using h⟩

theorem pairRigidity {L : Type*} [Fintype L] (hcard : 5 ≤ Fintype.card L)
    (p : L → L → ℝ) (hSym : ∀ a b, p a b = p b a) (s : ℝ)
    (tri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → p a b + p a c + p b c = s) :
    ∀ a b, a ≠ b → 3*p a b = s := by
  have row (i c d : L) (hic : i ≠ c) (hid : i ≠ d) (hcd : c ≠ d) :
      p i c = p i d := by
    obtain ⟨j, hji, hjc, hjd, _⟩ := outsideFour hcard i c d i
    obtain ⟨k, hki, hkc, hkd, hkj⟩ := outsideFour hcard i c d j
    linarith [tri i j c hji.symm hic hjc, tri i j d hji.symm hid hjd,
      tri i k c hki.symm hic hkc, tri i k d hki.symm hid hkd,
      tri j k c hkj.symm hjc hkc, tri j k d hkj.symm hjd hkd]
  intro a b hab
  obtain ⟨c,hca,hcb,_,_⟩ := outsideFour hcard a b a b
  linarith [tri a b c hab hca.symm hcb.symm,
    row a b c hab hca.symm hcb.symm, row b a c hab.symm hcb.symm hca.symm,
    hSym a b]

#print axioms pairRigidity

#print axioms localMomentIff
end
end BinaryRecognition
