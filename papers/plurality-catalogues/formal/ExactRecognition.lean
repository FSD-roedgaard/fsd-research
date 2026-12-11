import TripleConverse
import BinaryBayes

namespace BinaryRecognition
open Finset Verification
open scoped BigOperators
noncomputable section
variable {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]

/-- Direct all-posterior, real-weight recognition theorem. Here 2m=M,
and r=(M-1)/M is the weight of original questions after augmentation. -/
theorem exact_bayes_recognition (hn : 5 ≤ Fintype.card L) {m : ℕ} (hm : 0 < m)
    (size : Fintype.card L = 2*m ∨ Fintype.card L+1 = 2*m)
    (r : ℝ) (hr : r = (2*(m:ℝ)-1)/(2*m))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool) :
    (∀ (p : L → Unit → ℝ), (∀ l x, 0 ≤ p l x) →
      targetRisk p ≤ (8*r/3)*auditRisk w (questionLoss q) p) ↔
    ((∀ a b, a ≠ b → 2*r*mean w (fun i => unequal (q i a) (q i b)) = 1) ∧
     (∀ S : Finset L, 2 ≤ S.card →
      (S.card = 4 → 1 ≤ 16*mean (augWeight r w) (fun i => four (amplitude S (augQuestion q i)))) ∧
      (S.card = 6 → 1 ≤ 16*mean (augWeight r w) (fun i => six (amplitude S (augQuestion q i)))))) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by linarith)
  have hj := recognitionUnconditional hn hm size w hw ht q
  change ((∀ S : Finset L, 2 ≤ S.card →
    3*((S.card:ℝ)-1) ≤ 8*((2*(m:ℝ)-1)/(2*m))*mean w (fun i => (minority S (q i):ℝ))) ↔ _) at hj
  subst r
  refine Iff.trans ?_ hj
  rw [bayes_iff_lists w hw q]
  · constructor <;> intro h S hk <;> specialize h S hk <;> linarith
  · exact div_nonneg (mul_nonneg (by norm_num) hr0) (by norm_num)

/-- Converse for every catalogue and every n≥3. The small orders use the
uniform-triple test directly. For n≥5, a smaller coefficient would attain
the proposed target, forcing all pairs and every triple to be extremal. -/
theorem global_lower_bound (hn : 3 ≤ Fintype.card L) {m : ℕ} (hm : 0 < m)
    (size : Fintype.card L = 2*m ∨ Fintype.card L+1 = 2*m)
    (r : ℝ) (hr : r = (2*(m:ℝ)-1)/(2*m))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (C : ℝ) (hC : 0 ≤ C)
    (valid : ∀ (p : L → Unit → ℝ), (∀ l x, 0 ≤ p l x) →
        targetRisk p ≤ C*auditRisk w (questionLoss q) p) : 8*r/3 ≤ C := by
  classical
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset L)) (n := 3) (by simpa using hn)
  obtain ⟨a,b,c,ab,ac,bc,eqS⟩ := card_eq_three.mp hs
  let D := mean w (fun i => (minority S (q i):ℝ))
  have hD : 0 ≤ D := sum_nonneg (fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
  have hlist := (bayes_iff_lists w hw q C hC).mp valid S (by omega)
  change (S.card:ℝ)-1 ≤ C*D at hlist
  rw [hs] at hlist
  norm_num at hlist
  by_cases hn5 : 5 ≤ Fintype.card L
  · by_contra! low
    have target := (bayes_iff_lists w hw q (8*r/3) (by linarith)).mpr (by
      intro T hk
      have h := (bayes_iff_lists w hw q C hC).mp valid T hk
      exact h.trans (mul_le_mul_of_nonneg_right low.le
        (sum_nonneg (fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)))))
    obtain ⟨pair,_⟩ := (exact_bayes_recognition hn5 hm size r hr w hw ht q).mp target
    have split (i : I) : 2*(minority S (q i):ℝ) =
        unequal (q i a) (q i b) + unequal (q i a) (q i c) + unequal (q i b) (q i c) := by
      rw [eqS]
      cases ha : q i a <;> cases hb : q i b <;> cases hc : q i c <;>
        norm_num [minority,positives,filter_insert,filter_singleton,unequal,ab,ac,bc,ha,hb,hc]
    have he := congrArg (mean w) (funext split)
    simp only [scalar,plus] at he
    change 2*D = _ at he
    have he' := congrArg (fun x : ℝ => (2*r)*x) he
    dsimp only at he'
    simp only [mul_add,pair a b ab,pair a c ac,pair b c bc] at he'
    have hpos : 0 < D := by
      by_contra! h
      have e : D = 0 := le_antisymm h hD
      norm_num [e] at hlist
    have hcl := mul_lt_mul_of_pos_right low hpos
    linarith
  · have mm : m = 2 := by rcases size with hs|hs <;> omega
    subst m; norm_num at hr
    have ht3 (i : I) : (minority S (q i) : ℝ) ≤ 1 := by
      have hc := positives_le S (q i)
      rw [hs] at hc
      have hc' : minority S (q i) ≤ 1 := by unfold minority; rw [hs]; omega
      exact_mod_cast hc'
    have h1 := monotoneMean hw ht3
    rw [constant w ht] at h1
    change D ≤ 1 at h1
    linarith [mul_le_mul_of_nonneg_left h1 hC]

#print axioms global_lower_bound
#print axioms exact_bayes_recognition
end
end BinaryRecognition
