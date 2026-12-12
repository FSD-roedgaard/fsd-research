import Pairing

/-! Four finite pair balances suffice, so no compactness or limiting operation is needed. -/
namespace C06Local
noncomputable section

def fourTerms (P : ℝ → ℝ) (t a b : ℝ) : ℝ :=
  (two P t (a+b) + two P t (a-b))/2

def Smooth (P : ℝ → ℝ) : Prop :=
  ∀ t a b c : ℝ, a^2+b^2 = 2*c^2 → fourTerms P t a b ≤ fourTerms P t c c

variable {P : ℝ → ℝ}

theorem regroup (P : ℝ → ℝ) (x y z w : ℝ) :
    eight P x y z w = (fourTerms P (z+w) x y + fourTerms P (z-w) x y)/2 := by
  unfold eight fourTerms two
  ring_nf

theorem swap (P : ℝ → ℝ) (x y z w : ℝ) :
    eight P x y z w = eight P z w x y := by
  unfold eight
  ring_nf

theorem Smooth.first (H : Smooth P) (x y z w c : ℝ) (hc : x^2+y^2 = 2*c^2) :
    eight P x y z w ≤ eight P c c z w := by
  rw [regroup, regroup P c]
  exact div_le_div_of_nonneg_right (add_le_add (H _ _ _ _ hc) (H _ _ _ _ hc)) (by norm_num)

theorem Smooth.both (H : Smooth P) (x y z w a b : ℝ)
    (ha : x^2+y^2 = 2*a^2) (hb : z^2+w^2 = 2*b^2) :
    eight P x y z w ≤ eight P a a b b := by
  apply le_trans (H.first x y z w a ha)
  rw [swap P a a z w, swap P a a b b]
  exact H.first z w a a b hb

theorem Smooth.four (H : Smooth P) (x y z w a b : ℝ)
    (ha : x^2+y^2 = 2*a^2) (hb : z^2+w^2 = 2*b^2)
    (hn : x^2+y^2+z^2+w^2=1) :
    eight P x y z w ≤ (P 4 + 4*P 1 + 3*P 0)/8 := by
  have hn' : a^2+b^2 = 2*(1/2:ℝ)^2 := by linarith only [ha,hb,hn]
  apply le_trans (H.both _ _ _ _ _ _ ha hb)
  rw [show eight P a a b b = eight P a b a b by unfold eight; ring_nf]
  apply le_trans (H.both _ _ _ _ _ _ hn' hn')
  unfold eight
  norm_num
  exact le_of_eq (by ring)

#print axioms Smooth.four
end
end C06Local
