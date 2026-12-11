import LiftRows
import Upper

/-! The greedy base has actual linear covering rows. These, rather than an
    arbitrary minimizer's memory cells, supply the parity checks of the lift. -/
namespace C04Lift
open C04LiftRows C03Rate Real

theorem capacity (m n k t b : ℕ) (tp : 0<t) (sz : n+k≤2^t) (fits : (n+k)*2^t≤m)
    (h : (n+1)*2^n ≤ 2^b*n.choose k) :
    optimum m k + (n-b) + k*t ≤ m := by
  obtain ⟨G,hG⟩ := C04Upper.rows_of_capacity n k b h
  exact lift_rows G hG tp sz fits

theorem log_saving (m n k t : ℕ) (hnk : k≤n) (tp : 0<t) (sz : n+k≤2^t)
    (fits : (n+k)*2^t≤m) :
    ((k*t:ℕ):ℝ)*log 2 + log (n.choose k) - log ((n:ℝ)+1) - log 2 ≤
      ((m:ℝ)-(optimum m k:ℝ))*log 2 := by
  obtain ⟨b,h,logb⟩ := C04Upper.exists_capacity n k hnk
  have natbd := capacity m n k t b tp sz fits h
  have weak : optimum m k + n + k*t ≤ m + b := by omega
  have realbd : (optimum m k : ℝ)+n+(k*t:ℕ) ≤ (m:ℝ)+b := by exact_mod_cast weak
  have mulbd := mul_le_mul_of_nonneg_right realbd (log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [mulbd,logb]

#print axioms capacity
#print axioms log_saving
end C04Lift
