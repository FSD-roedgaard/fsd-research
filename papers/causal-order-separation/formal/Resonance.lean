/-
Lean 4.19.0, Std.
a,b,c,d count frequencies +1,-1,+n,-n in one product term.
Degree ignores constant factors. These statements concern integer weights,
not Fourier integration, chronology, probability, curvature or the
functional-analytic and differential-geometric parts of the argument.
-/
import Std

namespace Resonance

def Balanced (n a b c d : Nat) : Prop := a + n*c = b + n*d

theorem odd_return {n a b c d : Nat}
    (h : Balanced n a b c d) (odd : (a+b+c+d) % 2 = 1) :
    n+1 ≤ a+b+c+d := by
  unfold Balanced at h
  rcases Nat.lt_trichotomy c d with hlt | he | hgt
  · have hmul := Nat.mul_le_mul_left n (show c + 1 ≤ d from hlt)
    rw [Nat.mul_succ] at hmul
    omega
  · subst d
    omega
  · have hmul := Nat.mul_le_mul_left n (show d + 1 ≤ c from hgt)
    rw [Nat.mul_succ] at hmul
    omega

theorem first_return_iff {n a b c d : Nat} (ev : n % 2 = 0) :
    (Balanced n a b c d ∧ a+b+c+d = n+1) ↔
    ((a=n ∧ b=0 ∧ c=0 ∧ d=1) ∨ (a=0 ∧ b=n ∧ c=1 ∧ d=0)) := by
  constructor
  · rintro ⟨h, len⟩
    unfold Balanced at h
    rcases Nat.lt_trichotomy c d with hlt | he | hgt
    · have hmul := Nat.mul_le_mul_left n (show c + 1 ≤ d from hlt)
      rw [Nat.mul_succ] at hmul
      omega
    · subst d
      omega
    · have hmul := Nat.mul_le_mul_left n (show d + 1 ≤ c from hgt)
      rw [Nat.mul_succ] at hmul
      omega
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> simp [Balanced]

theorem first_odd_degree {n : Nat} (ev : n % 2 = 0) :
    (∃ a b c d, Balanced n a b c d ∧ (a+b+c+d) % 2 = 1 ∧ a+b+c+d = n+1) ∧
    ∀ a b c d, Balanced n a b c d → a+b+c+d ≤ n → (a+b+c+d) % 2 = 0 := by
  constructor
  · refine ⟨n,0,0,1,by simp [Balanced],?_,by simp⟩
    omega
  · intro a b c d h len
    have bound := odd_return h
    omega

#print axioms odd_return
#print axioms first_return_iff
#print axioms first_odd_degree

end Resonance
