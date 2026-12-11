import LineEndFreeBase
namespace LineEndFree
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem fast2560 : (List.range 128).all (fun i=>quick (2560+i))=true := by decide +kernel
theorem word2560 : (List.range 128).all (fun i=>checked (2560+i))=true := by simpa only [same] using fast2560
theorem fast2688 : (List.range 128).all (fun i=>quick (2688+i))=true := by decide +kernel
theorem word2688 : (List.range 128).all (fun i=>checked (2688+i))=true := by simpa only [same] using fast2688
theorem fast2816 : (List.range 128).all (fun i=>quick (2816+i))=true := by decide +kernel
theorem word2816 : (List.range 128).all (fun i=>checked (2816+i))=true := by simpa only [same] using fast2816
theorem fast2944 : (List.range 126).all (fun i=>quick (2944+i))=true := by decide +kernel
theorem word2944 : (List.range 126).all (fun i=>checked (2944+i))=true := by simpa only [same] using fast2944
#print axioms word2944
end LineEndFree
