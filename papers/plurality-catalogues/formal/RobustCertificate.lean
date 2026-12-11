import RecognitionBridge

namespace BinaryRecognition
open Finset
open scoped BigOperators
noncomputable section
variable {I L : Type*} [Fintype I]

theorem second_moment_upper (w : I → ℝ) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (δ : ℝ) (hp : ∀ a b, a ≠ b → 1 - 2 * mean w (fun i => unequal (q i a) (q i b)) ≤ δ)
    (S : Finset L) : mean w (fun i => (amplitude S (q i) : ℝ)^2) ≤
      S.card + (S.card : ℝ) * (S.card - 1) * δ := by
  classical
  have gram (a b : L) : mean w (fun i => sign (q i a) * sign (q i b)) ≤
      (if a = b then 1-δ else 0) + δ := by
    rw [mean_sign_product _ ht]
    by_cases h : a = b
    · subst b; simp [unequal, mean]
    · simpa [h] using hp a b h
  have expand (i : I) : (amplitude S (q i) : ℝ)^2 =
      ∑ a ∈ S, ∑ b ∈ S, sign (q i a) * sign (q i b) := by
    rw [square_amplitude,pow_two,sum_mul]; simp [mul_sum]
  calc
    _ = ∑ a ∈ S, ∑ b ∈ S, mean w (fun i => sign (q i a) * sign (q i b)) := by
      rw [congrArg (mean w) (funext expand), mean_finite_sum]
      apply sum_congr rfl; intro a ha; exact mean_finite_sum _ _ _
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((if a = b then 1-δ else 0) + δ) :=
      sum_le_sum (fun a _ => sum_le_sum (fun b _ => gram a b))
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
      simp [sum_ite, sum_const, nsmul_eq_mul]
      ring

lemma envelopeGeneral {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (u : I → ℕ) (a b c : ℝ) (h : ∀ i, a * (u i : ℝ) ≤ b * (u i : ℝ)^2 + c) :
    a * mean w (fun i => (u i : ℝ)) ≤ b * mean w (fun i => (u i : ℝ)^2) + c := by
  have he := monotoneMean hw h
  simpa only [plus, scalar, constant _ ht] using he

theorem robust_moment {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (k : ℕ) (hk : 2 ≤ k) (u : I → ℕ)
    (hr : ∀ i, u i ≤ k) (hpar : ∀ i, u i % 2 = k % 2)
    (δ e4 e6 B : ℝ) (hd : 0 ≤ δ)
    (hB : 2*δ ≤ B) (hB4 : 2*δ + 4*e4/3 ≤ B)
    (hB6 : δ + 4*e6/15 ≤ B)
    (hV : mean w (fun i => (u i : ℝ)^2) ≤ k+k*(k-1)*δ)
    (h4 : k = 4 → 1/16-e4 ≤ mean w (fun i => four (u i)))
    (h6 : k = 6 → 1/16-e6 ≤ mean w (fun i => six (u i))) :
    mean w (fun i => (u i : ℝ)) ≤ (k+3)/4 + (k-1)*B := by
  by_cases large : 9 ≤ k
  · let A : ℝ := (k+3)/4
    have hk' : (9:ℝ) ≤ k := by exact_mod_cast large
    have hA : 0 < A := by dsimp [A]; linarith
    have hv := envelopeGeneral hw ht u (2*A) 1 (A^2) (by
      intro i; nlinarith [sq_nonneg ((u i : ℝ)-A)])
    have hk9 := mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) (show 0 ≤ (k:ℝ)-9 by linarith)
    have hbd := mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) (show 0 ≤ B-2*δ by linarith)
    have hsd := mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) hd
    have hmain : (2*A)*mean w (fun i => (u i : ℝ)) ≤ (2*A)*(A+((k:ℝ)-1)*B) := by
      have hh := mul_nonneg (show 0 ≤ 2*A by linarith) hbd
      dsimp [A] at *; nlinarith
    exact (mul_le_mul_left (show 0 < 2*A by linarith)).mp hmain
  by_cases hfour : k=4
  · subst k
    have point (i : I) : 2*(u i : ℝ) + 8*four (u i) = (u i : ℝ)^2 := by
      have ha := hr i; have hb := hpar i
      rcases (show u i = 0 ∨ u i = 2 ∨ u i = 4 by omega) with e|e|e <;> norm_num [e,four]
    have hh := congrArg (mean w) (funext point)
    simp only [plus,scalar] at hh
    have hp := h4 rfl
    norm_num at hV ⊢
    linarith
  by_cases hsix : k=6
  · subst k
    have point (i : I) : 6*(u i : ℝ) + 8*six (u i) = (u i : ℝ)^2 + 8 := by
      have ha := hr i; have hb := hpar i
      rcases (show u i = 0 ∨ u i = 2 ∨ u i = 4 ∨ u i = 6 by omega) with e|e|e|e <;> norm_num [e,six]
    have hh := congrArg (mean w) (funext point)
    simp only [plus,scalar,constant _ ht] at hh
    have hp := h6 rfl
    norm_num at hV ⊢
    linarith
  by_cases odd : k % 2 = 1
  · have H := envelopeGeneral hw ht u 4 1 3 (by
      intro i; have p := hpar i
      rcases (show u i = 1 ∨ 3 ≤ u i by omega) with e|e
      · norm_num [e]
      · have e' : (3:ℝ) ≤ u i := by exact_mod_cast e
        nlinarith [mul_nonneg (show 0 ≤ (u i : ℝ)-1 by linarith) (show 0 ≤ (u i : ℝ)-3 by linarith)])
    rcases (show k = 3 ∨ k = 5 ∨ k = 7 by omega) with e|e|e <;> subst k <;> norm_num at hV ⊢ <;> linarith
  rcases (show k=2 ∨ k=8 by omega) with e|e
  · subst k
    have H := envelopeGeneral hw ht u 2 1 0 (by
      intro i; have ha := hr i; have hb := hpar i
      rcases (show u i=0 ∨ u i=2 by omega) with e|e <;> norm_num [e])
    norm_num at hV ⊢; linarith
  · subst k
    have H := envelopeGeneral hw ht u 6 1 8 (by
      intro i; have ha := hr i; have hb := hpar i
      rcases (show u i=0 ∨ u i=2 ∨ u i=4 ∨ u i=6 ∨ u i=8 by omega) with e|e|e|e|e <;> norm_num [e])
    norm_num at hV ⊢; linarith

/-- Full robust lower bound on the normalized minority of every list in the
original experiment, using pair and exceptional-list errors only. -/
theorem robust_subset_certificate (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (δ e4 e6 B : ℝ) (hd : 0 ≤ δ)
    (hB : 2*δ ≤ B) (hB4 : 2*δ + 4*e4/3 ≤ B) (hB6 : δ + 4*e6/15 ≤ B)
    (pair : ∀ a b, a ≠ b → 1 - 2*r * mean w (fun i => unequal (q i a) (q i b)) ≤ δ)
    (h4 : ∀ S : Finset L, S.card=4 → 1/16-e4 ≤ mean (augWeight r w) (fun i => four (amplitude S (augQuestion q i))))
    (h6 : ∀ S : Finset L, S.card=6 → 1/16-e6 ≤ mean (augWeight r w) (fun i => six (amplitude S (augQuestion q i))))
    (S : Finset L) (hk : 2 ≤ S.card) :
    (3-4*B)*((S.card : ℝ)-1) ≤ 8*r * mean w (fun i => (minority S (q i) : ℝ)) := by
  have total := augTotal r w ht
  have nonneg (i : Option I) : 0 ≤ augWeight r w i := by
    cases i with
    | none => exact sub_nonneg.mpr hr1
    | some i => exact mul_nonneg hr0 (hw i)
  have hp (a b : L) (hab : a ≠ b) :
      1 - 2 * mean (augWeight r w) (fun i => unequal (augQuestion q i a) (augQuestion q i b)) ≤ δ := by
    rw [augMean]
    simpa [augQuestion, unequal, mul_assoc] using pair a b hab
  have hh := robust_moment nonneg total S.card hk (fun i => amplitude S (augQuestion q i))
    (fun i => (amplitude_properties _ _).1) (fun i => (amplitude_properties _ _).2.1)
    δ e4 e6 B hd hB hB4 hB6 (second_moment_upper _ total _ δ hp S) (h4 S) (h6 S)
  have point (i : Option I) :
      (amplitude S (augQuestion q i) : ℝ) + 2 * (minority S (augQuestion q i) : ℝ) = S.card := by
    exact_mod_cast (amplitude_properties S (augQuestion q i)).2.2
  have he := congrArg (mean (augWeight r w)) (funext point)
  simp only [plus, scalar, constant _ total] at he
  have augMin : mean (augWeight r w) (fun i => (minority S (augQuestion q i) : ℝ)) =
      r * mean w (fun i => (minority S (q i) : ℝ)) := by
    rw [augMean]
    simp [augQuestion, minority, positives]
  rw [augMin] at he
  linarith

#print axioms robust_subset_certificate
#print axioms second_moment_upper
#print axioms robust_moment
end
end BinaryRecognition
