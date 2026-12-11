import FastTopology
namespace Recovery.FastTopology
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem pass1024 : (List.range 128).all (fun k=>check (1024+k))=true:=by decide +kernel
#print axioms pass1024
theorem pass1152 : (List.range 128).all (fun k=>check (1152+k))=true:=by decide +kernel
#print axioms pass1152
theorem pass1280 : (List.range 128).all (fun k=>check (1280+k))=true:=by decide +kernel
#print axioms pass1280
theorem pass1408 : (List.range 128).all (fun k=>check (1408+k))=true:=by decide +kernel
#print axioms pass1408
end Recovery.FastTopology
