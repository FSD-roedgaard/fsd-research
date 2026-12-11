import LineEndFreeBase
namespace LineEndFree
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem fast512 : (List.range 128).all (fun i=>quick (512+i))=true := by decide +kernel
theorem word512 : (List.range 128).all (fun i=>checked (512+i))=true := by simpa only [same] using fast512
theorem fast640 : (List.range 128).all (fun i=>quick (640+i))=true := by decide +kernel
theorem word640 : (List.range 128).all (fun i=>checked (640+i))=true := by simpa only [same] using fast640
theorem fast768 : (List.range 128).all (fun i=>quick (768+i))=true := by decide +kernel
theorem word768 : (List.range 128).all (fun i=>checked (768+i))=true := by simpa only [same] using fast768
theorem fast896 : (List.range 128).all (fun i=>quick (896+i))=true := by decide +kernel
theorem word896 : (List.range 128).all (fun i=>checked (896+i))=true := by simpa only [same] using fast896
#print axioms word896
end LineEndFree
