import LineEndFreeBase
namespace LineEndFree
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem fast1536 : (List.range 128).all (fun i=>quick (1536+i))=true := by decide +kernel
theorem word1536 : (List.range 128).all (fun i=>checked (1536+i))=true := by simpa only [same] using fast1536
theorem fast1664 : (List.range 128).all (fun i=>quick (1664+i))=true := by decide +kernel
theorem word1664 : (List.range 128).all (fun i=>checked (1664+i))=true := by simpa only [same] using fast1664
theorem fast1792 : (List.range 128).all (fun i=>quick (1792+i))=true := by decide +kernel
theorem word1792 : (List.range 128).all (fun i=>checked (1792+i))=true := by simpa only [same] using fast1792
theorem fast1920 : (List.range 128).all (fun i=>quick (1920+i))=true := by decide +kernel
theorem word1920 : (List.range 128).all (fun i=>checked (1920+i))=true := by simpa only [same] using fast1920
#print axioms word1920
end LineEndFree
