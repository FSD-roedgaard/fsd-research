import FreeEndQBase
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndQ
open CoeffEndQ
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem group8 : groupAt 8=true:=by decide +kernel
#print axioms group8
theorem group9 : groupAt 9=true:=by decide +kernel
#print axioms group9
theorem group10 : groupAt 10=true:=by decide +kernel
#print axioms group10
theorem group11 : groupAt 11=true:=by decide +kernel
#print axioms group11
theorem group12 : groupAt 12=true:=by decide +kernel
#print axioms group12
theorem group13 : groupAt 13=true:=by decide +kernel
#print axioms group13
theorem group14 : groupAt 14=true:=by decide +kernel
#print axioms group14
theorem group15 : groupAt 15=true:=by decide +kernel
#print axioms group15
end FreeEndQ
