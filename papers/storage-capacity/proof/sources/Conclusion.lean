import Capacity
import Bridge

namespace C06
open Real Filter
open scoped Topology

theorem finite : C06Limit.FiniteMoment :=
  C06Limit.bridge Capacity.transform

theorem entropy_rate (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1/2) :
    C04Rate.rate a ha = 1-C06Limit.binaryEntropy a :=
  C06Limit.capacity Capacity.transform a ha hu

theorem capacity_limit (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1/2) :
    Tendsto (fun m : ℕ => C03Dense.used a m / m) atTop
      (𝓝 (1-C06Limit.binaryEntropy a)) :=
  C06Limit.capacity_limit Capacity.transform a ha hu

#print axioms Capacity.exact_bank
#print axioms Capacity.physical_moment
#print axioms finite
#print axioms entropy_rate
#print axioms capacity_limit
end C06
