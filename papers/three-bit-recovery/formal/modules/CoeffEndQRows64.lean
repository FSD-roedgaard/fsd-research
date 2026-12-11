import CoeffEndQContext
namespace CoeffEndQ
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem row64 : rowOK 64 = true := by decide +kernel
theorem row65 : rowOK 65 = true := by decide +kernel
theorem row66 : rowOK 66 = true := by decide +kernel
theorem row67 : rowOK 67 = true := by decide +kernel
theorem row68 : rowOK 68 = true := by decide +kernel
theorem row69 : rowOK 69 = true := by decide +kernel
theorem row70 : rowOK 70 = true := by decide +kernel
theorem row71 : rowOK 71 = true := by decide +kernel
#print axioms row64
end CoeffEndQ
