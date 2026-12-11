import FreeEndQBase
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndQ
open CoeffEndQ
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem group24 : groupAt 24=true:=by decide +kernel
#print axioms group24
theorem group25 : groupAt 25=true:=by decide +kernel
#print axioms group25
theorem group26 : groupAt 26=true:=by decide +kernel
#print axioms group26
theorem group27 : groupAt 27=true:=by decide +kernel
#print axioms group27
theorem group28 : groupAt 28=true:=by decide +kernel
#print axioms group28
theorem group29 : groupAt 29=true:=by decide +kernel
#print axioms group29
theorem group30 : groupAt 30=true:=by decide +kernel
#print axioms group30
theorem group31 : groupAt 31=true:=by decide +kernel
#print axioms group31
end FreeEndQ
