import LineEndFreeBase
namespace LineEndFree
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem fast2048 : (List.range 128).all (fun i=>quick (2048+i))=true := by decide +kernel
theorem word2048 : (List.range 128).all (fun i=>checked (2048+i))=true := by simpa only [same] using fast2048
theorem fast2176 : (List.range 128).all (fun i=>quick (2176+i))=true := by decide +kernel
theorem word2176 : (List.range 128).all (fun i=>checked (2176+i))=true := by simpa only [same] using fast2176
theorem fast2304 : (List.range 128).all (fun i=>quick (2304+i))=true := by decide +kernel
theorem word2304 : (List.range 128).all (fun i=>checked (2304+i))=true := by simpa only [same] using fast2304
theorem fast2432 : (List.range 128).all (fun i=>quick (2432+i))=true := by decide +kernel
theorem word2432 : (List.range 128).all (fun i=>checked (2432+i))=true := by simpa only [same] using fast2432
#print axioms word2432
end LineEndFree
