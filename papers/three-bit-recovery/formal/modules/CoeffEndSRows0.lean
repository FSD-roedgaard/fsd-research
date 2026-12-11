import CoeffEndSContext
namespace CoeffEndS
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem row0 : rowOK 0 = true := by decide +kernel
theorem row1 : rowOK 1 = true := by decide +kernel
theorem row2 : rowOK 2 = true := by decide +kernel
theorem row3 : rowOK 3 = true := by decide +kernel
theorem row4 : rowOK 4 = true := by decide +kernel
theorem row5 : rowOK 5 = true := by decide +kernel
theorem row6 : rowOK 6 = true := by decide +kernel
theorem row7 : rowOK 7 = true := by decide +kernel
#print axioms row0
end CoeffEndS
