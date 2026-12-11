import FastTopology
namespace Recovery.FastTopology
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem pass2560 : (List.range 128).all (fun k=>check (2560+k))=true:=by decide +kernel
#print axioms pass2560
theorem pass2688 : (List.range 128).all (fun k=>check (2688+k))=true:=by decide +kernel
#print axioms pass2688
theorem pass2816 : (List.range 128).all (fun k=>check (2816+k))=true:=by decide +kernel
#print axioms pass2816
theorem pass2944 : (List.range 126).all (fun k=>check (2944+k))=true:=by decide +kernel
#print axioms pass2944
end Recovery.FastTopology
