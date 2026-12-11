import FreeEndSBase
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndS
open CoeffEndS
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem group40 : groupAt 40=true:=by decide +kernel
#print axioms group40
theorem group41 : groupAt 41=true:=by decide +kernel
#print axioms group41
theorem group42 : groupAt 42=true:=by decide +kernel
#print axioms group42
theorem group43 : groupAt 43=true:=by decide +kernel
#print axioms group43
theorem group44 : groupAt 44=true:=by decide +kernel
#print axioms group44
theorem group45 : groupAt 45=true:=by decide +kernel
#print axioms group45
theorem group46 : groupAt 46=true:=by decide +kernel
#print axioms group46
theorem group47 : groupAt 47=true:=by decide +kernel
#print axioms group47
end FreeEndS
