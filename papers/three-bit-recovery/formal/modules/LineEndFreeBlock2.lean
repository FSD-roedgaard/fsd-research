import LineEndFreeBase
namespace LineEndFree
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem fast1024 : (List.range 128).all (fun i=>quick (1024+i))=true := by decide +kernel
theorem word1024 : (List.range 128).all (fun i=>checked (1024+i))=true := by simpa only [same] using fast1024
theorem fast1152 : (List.range 128).all (fun i=>quick (1152+i))=true := by decide +kernel
theorem word1152 : (List.range 128).all (fun i=>checked (1152+i))=true := by simpa only [same] using fast1152
theorem fast1280 : (List.range 128).all (fun i=>quick (1280+i))=true := by decide +kernel
theorem word1280 : (List.range 128).all (fun i=>checked (1280+i))=true := by simpa only [same] using fast1280
theorem fast1408 : (List.range 128).all (fun i=>quick (1408+i))=true := by decide +kernel
theorem word1408 : (List.range 128).all (fun i=>checked (1408+i))=true := by simpa only [same] using fast1408
#print axioms word1408
end LineEndFree
