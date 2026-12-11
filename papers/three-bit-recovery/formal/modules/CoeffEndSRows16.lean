import CoeffEndSContext
namespace CoeffEndS
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem row16 : rowOK 16 = true := by decide +kernel
theorem row17 : rowOK 17 = true := by decide +kernel
theorem row18 : rowOK 18 = true := by decide +kernel
theorem row19 : rowOK 19 = true := by decide +kernel
theorem row20 : rowOK 20 = true := by decide +kernel
theorem row21 : rowOK 21 = true := by decide +kernel
theorem row22 : rowOK 22 = true := by decide +kernel
theorem row23 : rowOK 23 = true := by decide +kernel
#print axioms row16
end CoeffEndS
