import Assembly
import LiftCapacity

namespace C04GrowingSparse
open Real Filter C04Assembly
open scoped Topology

theorem supply : FiniteSupply := by
  intro m k n t _ kn arm
  rcases arm with ⟨rfl,rfl⟩ | ⟨tp,sz,fit⟩
  · have h := C04Upper.log_upper n k kn.le
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add]
    linarith
  · simpa only [Nat.cast_mul] using C04Lift.log_saving m n k t kn.le tp sz fit

/-- Complete second-order growing-sparse storage theorem for unrestricted cached
    Boolean functions wired anywhere in the online XOR/AND circuit. -/
theorem operational (m k : ℕ → ℕ)
    (grow : Tendsto k atTop atTop) (sparse : Tendsto (fun i => (m i:ℝ)/k i) atTop atTop) :
    Tendsto (fun i => ((m i:ℝ)-C03Rate.optimum (m i) (k i))/(k i)-
      (log ((m i:ℝ)/k i)/log 2)) atTop (𝓝 (1/log 2)) :=
  complete_bits supply m k grow sparse

#print axioms supply
#print axioms operational
end C04GrowingSparse
