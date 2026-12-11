import CoeffEndQContext
namespace CoeffEndQ
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem row8 : rowOK 8 = true := by decide +kernel
theorem row9 : rowOK 9 = true := by decide +kernel
theorem row10 : rowOK 10 = true := by decide +kernel
theorem row11 : rowOK 11 = true := by decide +kernel
theorem row12 : rowOK 12 = true := by decide +kernel
theorem row13 : rowOK 13 = true := by decide +kernel
theorem row14 : rowOK 14 = true := by decide +kernel
theorem row15 : rowOK 15 = true := by decide +kernel
#print axioms row8
end CoeffEndQ
