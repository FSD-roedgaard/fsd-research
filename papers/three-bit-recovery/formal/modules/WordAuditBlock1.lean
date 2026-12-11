import FastTopology
namespace Recovery.FastTopology
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem pass512 : (List.range 128).all (fun k=>check (512+k))=true:=by decide +kernel
#print axioms pass512
theorem pass640 : (List.range 128).all (fun k=>check (640+k))=true:=by decide +kernel
#print axioms pass640
theorem pass768 : (List.range 128).all (fun k=>check (768+k))=true:=by decide +kernel
#print axioms pass768
theorem pass896 : (List.range 128).all (fun k=>check (896+k))=true:=by decide +kernel
#print axioms pass896
end Recovery.FastTopology
