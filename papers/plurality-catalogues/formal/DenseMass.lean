import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp


namespace BinaryRecognition
noncomputable section

def denseMass (m k h : ℕ) : ℝ :=
  (k.choose h : ℝ) * ((2*m-k).choose (m-h) : ℝ) / ((2*m).choose m : ℝ)

theorem choose_falling (m k h : ℕ) (hk : k ≤ m) (hh : h ≤ k) :
    (2*m-k).choose (m-h) * (2*m).descFactorial k =
    (2*m).choose m * m.descFactorial h * m.descFactorial (k-h) := by
  have hleft := Nat.choose_mul_factorial_mul_factorial
    (show m-h ≤ 2*m-k by omega)
  have t : 2*m-k-(m-h) = m-(k-h) := by omega
  rw [t] at hleft
  have hright := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  rw [show 2*m-m=m by omega] at hright
  have hd := Nat.factorial_mul_descFactorial (show k ≤ 2*m by omega)
  have he := Nat.factorial_mul_descFactorial (show h ≤ m by omega)
  have hf := Nat.factorial_mul_descFactorial (show k-h ≤ m by omega)
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.factorial_pos (m-h)) (Nat.factorial_pos (m-(k-h))))
  calc
    _ = ((2*m-k).choose (m-h) * (m-h).factorial * (m-(k-h)).factorial) *
      (2*m).descFactorial k := by ring
    _ = (2*m).factorial := by rw [hleft, hd]
    _ = (2*m).choose m * m.factorial * m.factorial := hright.symm
    _ = (2*m).choose m * ((m-h).factorial * m.descFactorial h) *
        ((m-(k-h)).factorial*m.descFactorial (k-h)) := by rw [he,hf]
    _ = _ := by ring

theorem denseFalling (m k h : ℕ) (hk : k ≤ m) (hh : h ≤ k) :
    denseMass m k h * ((2*m).descFactorial k : ℝ) =
      (k.choose h : ℝ) * (m.descFactorial h : ℝ) * (m.descFactorial (k-h) : ℝ) := by
  have H : ((2*m-k).choose (m-h) : ℝ) * ((2*m).descFactorial k : ℝ) =
      ((2*m).choose m : ℝ) * (m.descFactorial h : ℝ) * (m.descFactorial (k-h) : ℝ) := by
    exact_mod_cast choose_falling m k h hk hh
  have den : ((2*m).choose m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show m ≤ 2*m by omega))
  rw [denseMass, div_mul_eq_mul_div, div_eq_iff den]
  calc
    _ = (k.choose h : ℝ) * (((2*m-k).choose (m-h) : ℝ) * ((2*m).descFactorial k : ℝ)) := by ring
    _ = _ := by rw [H]; ring

theorem densePair (m : ℕ) (hm : 2 ≤ m) :
    2 * ((2*(m : ℝ)-1)/(2*m)) * denseMass m 2 1 = 1 := by
  have H := denseFalling m 2 1 hm (by decide)
  have p : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  simp (disch := omega) [Nat.descFactorial, Nat.cast_sub, Nat.choose] at H
  field_simp
  nlinarith

theorem denseFour (m : ℕ) (hm : 9 ≤ m) :
    1/16 ≤ denseMass m 4 0 + denseMass m 4 4 := by
  have h0 := denseFalling m 4 0 (by omega) (by decide)
  have h4 := denseFalling m 4 4 (by omega) (by decide)
  have hp : 0 < ((2*m).descFactorial 4 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun he => by
      have := (Nat.descFactorial_eq_zero_iff_lt).mp he
      omega)
  apply le_of_mul_le_mul_right (a := ((2*m).descFactorial 4 : ℝ)) _ hp
  rw [add_mul, h0, h4]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp (disch := omega) [Nat.descFactorial, Nat.cast_sub, Nat.choose]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem denseSix (m : ℕ) (hm : 9 ≤ m) :
    1/16 ≤ denseMass m 6 3 := by
  have h3 := denseFalling m 6 3 (by omega) (by decide)
  have hp : 0 < ((2*m).descFactorial 6 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun he => by
      have := (Nat.descFactorial_eq_zero_iff_lt).mp he
      omega)
  apply le_of_mul_le_mul_right (a := ((2*m).descFactorial 6 : ℝ)) _ hp
  rw [h3]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp (disch := omega) [Nat.descFactorial, Nat.cast_sub, Nat.choose]
  apply sub_nonneg.mp
  ring_nf
  positivity

#print axioms densePair
#print axioms denseFour
#print axioms denseSix
end
end BinaryRecognition
