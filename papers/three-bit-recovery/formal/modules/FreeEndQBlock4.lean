import FreeEndQBase
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndQ
open CoeffEndQ
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem group32 : groupAt 32=true:=by decide +kernel
#print axioms group32
theorem group33 : groupAt 33=true:=by decide +kernel
#print axioms group33
theorem group34 : groupAt 34=true:=by decide +kernel
#print axioms group34
theorem group35 : groupAt 35=true:=by decide +kernel
#print axioms group35
theorem group36 : groupAt 36=true:=by decide +kernel
#print axioms group36
theorem group37 : groupAt 37=true:=by decide +kernel
#print axioms group37
theorem group38 : groupAt 38=true:=by decide +kernel
#print axioms group38
theorem group39 : groupAt 39=true:=by decide +kernel
#print axioms group39
end FreeEndQ
