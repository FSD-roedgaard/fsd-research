import LineEndFreeBase
namespace LineEndFree
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem fast0 : (List.range 128).all (fun i=>quick (0+i))=true := by decide +kernel
theorem word0 : (List.range 128).all (fun i=>checked (0+i))=true := by simpa only [same] using fast0
theorem fast128 : (List.range 128).all (fun i=>quick (128+i))=true := by decide +kernel
theorem word128 : (List.range 128).all (fun i=>checked (128+i))=true := by simpa only [same] using fast128
theorem fast256 : (List.range 128).all (fun i=>quick (256+i))=true := by decide +kernel
theorem word256 : (List.range 128).all (fun i=>checked (256+i))=true := by simpa only [same] using fast256
theorem fast384 : (List.range 128).all (fun i=>quick (384+i))=true := by decide +kernel
theorem word384 : (List.range 128).all (fun i=>checked (384+i))=true := by simpa only [same] using fast384
#print axioms word384
end LineEndFree
