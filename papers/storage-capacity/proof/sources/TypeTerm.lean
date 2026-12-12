import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace C04Type
open Finset

def term (m k j : Nat) := m.choose j * k^j * (m-k)^(m-j)

theorem step (m k j) (hj : j<m) :
    term m k (j+1)*((j+1)*(m-k)) = term m k j *((m-j)*k) := by
  have he : m-j = (m-(j+1))+1 := by omega
  have eqn := Nat.choose_succ_right_eq m j
  unfold term
  calc _ = (m.choose (j+1)*(j+1))*k^(j+1)*(m-k)^(m-j) := by
             rw [he,pow_succ (m-k)]; ring
       _ = _ := by rw [eqn,pow_succ k]; ring

theorem inc (m k j) (hj : j<k) (hk : k<m) : term m k j ≤ term m k (j+1) := by
  have hh : (j+1)*(m-k)≤(m-j)*k := by
    rw [Nat.mul_comm (m-j)]; exact Nat.mul_le_mul hj (Nat.sub_le_sub_left (by omega) m)
  have e:=step m k j (by omega)
  apply Nat.le_of_mul_le_mul_right (c:=(j+1)*(m-k))
  · rw [e]; exact Nat.mul_le_mul_left _ hh
  · exact Nat.mul_pos (by omega) (by omega)

theorem dec (m k j) (hj : k≤j) (hjm : j<m) : term m k (j+1) ≤ term m k j := by
  have hh : (m-j)*k≤(j+1)*(m-k) := by
    rw [Nat.mul_comm (m-j)]; exact Nat.mul_le_mul (by omega) (Nat.sub_le_sub_left hj m)
  apply Nat.le_of_mul_le_mul_right (c:=(j+1)*(m-k))
  · rw [step _ _ _ hjm]; exact Nat.mul_le_mul_left _ hh
  · exact Nat.mul_pos (by omega) (by omega)

theorem max_term (m k j) (hk : k<m) (hj : j≤m) : term m k j ≤ term m k k := by
  by_cases h : j≤k
  · have go (u : Nat) (hju : j≤u) (hu : u≤k) : term m k j ≤ term m k u := by
      induction u with
      | zero => have e : j=0 := by omega
                simp [e]
      | succ u ih =>
        by_cases eqn : j=u+1
        · rw [eqn]
        · exact (ih (by omega) (by omega)).trans (inc _ _ _ (by omega) hk)
    exact go k h le_rfl
  · have go (u : Nat) (hku : k≤u) (hu : u≤m) : term m k u≤term m k k := by
      induction u with
      | zero => have e : k=0 := by omega
                simp [e]
      | succ u ih =>
        by_cases eqn : k=u+1
        · rw [eqn]
        · exact (dec _ _ _ (by omega) (by omega)).trans (ih (by omega) (by omega))
    exact go j (by omega) hj

/-- Finite type lower bound for a particular binomial coefficient. -/
theorem choose_type (m k : Nat) (hk : k<m) :
    m^m ≤ (m+1)*m.choose k*k^k*(m-k)^(m-k) := by
  have e : k+(m-k)=m := by omega
  calc m^m = ∑ j ∈ Finset.range (m+1), term m k j := by
              conv_lhs => arg 1; rw [← e]
              rw [add_pow]; apply Finset.sum_congr rfl; intro j _; unfold term; rw [Nat.cast_id]; ring
       _ ≤ ∑ _j ∈ Finset.range (m+1), term m k k :=
             Finset.sum_le_sum (fun j hj => max_term m k j hk (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
       _ = _ := by simp [term]; ring

#print axioms choose_type
end C04Type
