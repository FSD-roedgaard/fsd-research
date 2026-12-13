import Std
/-! Direct integer witness. The correspondence to the entropy expression
is an ordinary written logarithm calculation in README.md. -/
namespace H05

/- p = 7/700, all nonzero tags uniform on active positions and zero elsewhere.
This is the integer comparison with 56/131. No decimal approximations. -/
set_option maxHeartbeats 13000000 in
set_option exponentiation.threshold 1500 in
theorem shifted_witness :
    (700^225)^700 * 7^652 * (693^168)^693 < (3^393)^3 * (697^393)^697 := by
  decide

/- The primary common-kernel witness for the same law gives 50/117. -/
set_option maxHeartbeats 13000000 in
set_option exponentiation.threshold 1500 in
theorem kernel_witness :
    (700^201)^700 * 7^581 * (693^150)^693 < 3^1053 * (697^351)^697 := by
  decide

#print axioms H05.kernel_witness
theorem strict_improvement : 50 * 131 < 56 * 117 ∧ 56 * 7 < 3 * 131 := by decide

/-- Sign of the first-order coefficient at d = 3. -/
theorem small_p : 7^5 < 3^9 := by decide

/-- The two-term artanh bound used in the all-d estimate. -/
theorem log_two_comparison : 29 * 81 < 56 * 42 := by decide

#print axioms H05.shifted_witness
#print axioms H05.strict_improvement
#print axioms H05.small_p
#print axioms H05.log_two_comparison
end H05
