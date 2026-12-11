import FreeEndSBase
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndS
open CoeffEndS
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem group0 : groupAt 0=true:=by decide +kernel
#print axioms group0
theorem group1 : groupAt 1=true:=by decide +kernel
#print axioms group1
theorem group2 : groupAt 2=true:=by decide +kernel
#print axioms group2
theorem group3 : groupAt 3=true:=by decide +kernel
#print axioms group3
theorem group4 : groupAt 4=true:=by decide +kernel
#print axioms group4
theorem group5 : groupAt 5=true:=by decide +kernel
#print axioms group5
theorem group6 : groupAt 6=true:=by decide +kernel
#print axioms group6
theorem group7 : groupAt 7=true:=by decide +kernel
#print axioms group7
end FreeEndS
