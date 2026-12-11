import ExactFrontier

 
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords

def ErrorBound (w v K : ℝ) : Prop :=
  ∀ (d : ℕ) (pp mm pm mp : Mat (Fin d)),
    pp.PosSemidef → mm.PosSemidef → pm.PosSemidef → mp.PosSemidef →
    ev 1 pp + ev 1 mm + ev 1 pm + ev 1 mp = 1 →
    ∃ Q : FourPOVM (Fin d), ∀ O T : Mat (Fin d),
      ((1:Mat (Fin d))-O).PosSemidef → ((1:Mat (Fin d))+O).PosSemidef →
      ((1:Mat (Fin d))-T).PosSemidef → ((1:Mat (Fin d))+T).PosSemidef →
      1-guess Q pp mm pm mp ≤ K *
        ((1-(w*ev O (dFirst pp mm pm mp) + v*ev T (dSecond pp mm pm mp)))/2)

theorem error_iff_support (w v K : ℝ) :
    ErrorBound w v K ↔ Admissible w v (1-K/2) (K/2) := by
  constructor <;> intro h d pp mm pm mp h1 h2 h3 h4 mass <;>
    obtain ⟨Q,hh⟩ := h d pp mm pm mp h1 h2 h3 h4 mass <;>
    refine ⟨Q,?_⟩ <;> intro O T p q s t <;> have le := hh O T p q s t <;> linarith only [le]

theorem sharpError (w v r K : ℝ) (hw : 0≤w) (hv : 0≤v) (hwv : w+v=1)
    (hr : 0≤r) (hr2 : r^2=w^2+v^2) (hK : 0≤K) :
    ErrorBound w v K ↔ 1≤(1-r)*K := by
  rw [error_iff_support,exactAffineFrontier w v r (1-K/2) (K/2) hw hv hwv hr hr2 (by linarith)]
  constructor
  · rintro ⟨_,h,_,_⟩
    linarith
  · intro h
    have half : 1/2≤r := by
      by_contra! hr'
      have lo := mul_self_lt_mul_self hr hr'
      nlinarith [sq_nonneg (w-v)]
    have hk := mul_le_mul_of_nonneg_right half hK
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem finiteSharpCoefficient (w v r K : ℝ) (hw : 0≤w) (hv : 0≤v) (hwv : w+v=1)
    (hr : 0≤r) (hr2 : r^2=w^2+v^2) (hint : r<1) (hK : 0≤K) :
    ErrorBound w v K ↔ 1/(1-r)≤K := by
  rw [sharpError w v r K hw hv hwv hr hr2 hK,div_le_iff₀ (by linarith : 0<1-r),mul_comm]

#print axioms sharpError
#print axioms finiteSharpCoefficient
end FiniteRecords
