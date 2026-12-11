import FastTopology
namespace Recovery.FastTopology
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem pass2048 : (List.range 128).all (fun k=>check (2048+k))=true:=by decide +kernel
#print axioms pass2048
theorem pass2176 : (List.range 128).all (fun k=>check (2176+k))=true:=by decide +kernel
#print axioms pass2176
theorem pass2304 : (List.range 128).all (fun k=>check (2304+k))=true:=by decide +kernel
#print axioms pass2304
theorem pass2432 : (List.range 128).all (fun k=>check (2432+k))=true:=by decide +kernel
#print axioms pass2432
end Recovery.FastTopology
