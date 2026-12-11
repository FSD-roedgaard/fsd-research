import FreeEndQBase
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndQ
open CoeffEndQ
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem group16 : groupAt 16=true:=by decide +kernel
#print axioms group16
theorem group17 : groupAt 17=true:=by decide +kernel
#print axioms group17
theorem group18 : groupAt 18=true:=by decide +kernel
#print axioms group18
theorem group19 : groupAt 19=true:=by decide +kernel
#print axioms group19
theorem group20 : groupAt 20=true:=by decide +kernel
#print axioms group20
theorem group21 : groupAt 21=true:=by decide +kernel
#print axioms group21
theorem group22 : groupAt 22=true:=by decide +kernel
#print axioms group22
theorem group23 : groupAt 23=true:=by decide +kernel
#print axioms group23
end FreeEndQ
