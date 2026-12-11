import FastTopology
namespace Recovery.FastTopology
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem pass1536 : (List.range 128).all (fun k=>check (1536+k))=true:=by decide +kernel
#print axioms pass1536
theorem pass1664 : (List.range 128).all (fun k=>check (1664+k))=true:=by decide +kernel
#print axioms pass1664
theorem pass1792 : (List.range 128).all (fun k=>check (1792+k))=true:=by decide +kernel
#print axioms pass1792
theorem pass1920 : (List.range 128).all (fun k=>check (1920+k))=true:=by decide +kernel
#print axioms pass1920
end Recovery.FastTopology
