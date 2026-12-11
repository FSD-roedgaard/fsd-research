import FastTopology
namespace Recovery.FastTopology
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem pass0 : (List.range 128).all (fun k=>check (0+k))=true:=by decide +kernel
#print axioms pass0
theorem pass128 : (List.range 128).all (fun k=>check (128+k))=true:=by decide +kernel
#print axioms pass128
theorem pass256 : (List.range 128).all (fun k=>check (256+k))=true:=by decide +kernel
#print axioms pass256
theorem pass384 : (List.range 128).all (fun k=>check (384+k))=true:=by decide +kernel
#print axioms pass384
end Recovery.FastTopology
