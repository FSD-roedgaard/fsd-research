import CoeffEndSContext
namespace CoeffEndS
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem row32 : rowOK 32 = true := by decide +kernel
theorem row33 : rowOK 33 = true := by decide +kernel
theorem row34 : rowOK 34 = true := by decide +kernel
theorem row35 : rowOK 35 = true := by decide +kernel
theorem row36 : rowOK 36 = true := by decide +kernel
theorem row37 : rowOK 37 = true := by decide +kernel
theorem row38 : rowOK 38 = true := by decide +kernel
theorem row39 : rowOK 39 = true := by decide +kernel
#print axioms row32
end CoeffEndS
