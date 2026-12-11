import WordBook
import FiberHeaders
import PairVolumeAdapter
import BatchCoverage
import WordAuditBlock0
import WordAuditBlock1
import WordAuditBlock2
import WordAuditBlock3
import WordAuditBlock4
import WordAuditBlock5
open Recovery.CoeffKernel
namespace WordTopology
def checkIndex (i:Nat) : Bool := checkPerm long[i]! long orb[i]! && (fib[i]!).all (fun p=>p.1<94 && p.2<94 && decide (reduced long[p.1]! long[p.2]! = long[i]!))
theorem labels0 : (List.range 128).all (fun k=>checkIndex (0+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass0
theorem labels128 : (List.range 128).all (fun k=>checkIndex (128+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass128
theorem labels256 : (List.range 128).all (fun k=>checkIndex (256+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass256
theorem labels384 : (List.range 128).all (fun k=>checkIndex (384+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass384
theorem labels512 : (List.range 128).all (fun k=>checkIndex (512+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass512
theorem labels640 : (List.range 128).all (fun k=>checkIndex (640+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass640
theorem labels768 : (List.range 128).all (fun k=>checkIndex (768+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass768
theorem labels896 : (List.range 128).all (fun k=>checkIndex (896+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass896
theorem labels1024 : (List.range 128).all (fun k=>checkIndex (1024+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1024
theorem labels1152 : (List.range 128).all (fun k=>checkIndex (1152+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1152
theorem labels1280 : (List.range 128).all (fun k=>checkIndex (1280+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1280
theorem labels1408 : (List.range 128).all (fun k=>checkIndex (1408+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1408
theorem labels1536 : (List.range 128).all (fun k=>checkIndex (1536+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1536
theorem labels1664 : (List.range 128).all (fun k=>checkIndex (1664+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1664
theorem labels1792 : (List.range 128).all (fun k=>checkIndex (1792+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1792
theorem labels1920 : (List.range 128).all (fun k=>checkIndex (1920+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass1920
theorem labels2048 : (List.range 128).all (fun k=>checkIndex (2048+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2048
theorem labels2176 : (List.range 128).all (fun k=>checkIndex (2176+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2176
theorem labels2304 : (List.range 128).all (fun k=>checkIndex (2304+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2304
theorem labels2432 : (List.range 128).all (fun k=>checkIndex (2432+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2432
theorem labels2560 : (List.range 128).all (fun k=>checkIndex (2560+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2560
theorem labels2688 : (List.range 128).all (fun k=>checkIndex (2688+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2688
theorem labels2816 : (List.range 128).all (fun k=>checkIndex (2816+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2816
theorem labels2944 : (List.range 126).all (fun k=>checkIndex (2944+k))=true:=by
  simpa only [checkIndex,Recovery.FastTopology.check_eq] using Recovery.FastTopology.pass2944
theorem eachLabel (i:Fin 3070) : checkIndex i.val=true := by
  apply cover3070 checkIndex _ i
  intro b;fin_cases b
  · exact labels0
  · exact labels128
  · exact labels256
  · exact labels384
  · exact labels512
  · exact labels640
  · exact labels768
  · exact labels896
  · exact labels1024
  · exact labels1152
  · exact labels1280
  · exact labels1408
  · exact labels1536
  · exact labels1664
  · exact labels1792
  · exact labels1920
  · exact labels2048
  · exact labels2176
  · exact labels2304
  · exact labels2432
  · exact labels2560
  · exact labels2688
  · exact labels2816
  · exact labels2944
#print axioms eachLabel
open Recovery.TopologyAdapter Recovery.TopologyHeaders
def flattened : List Nat := fib.toList.flatMap (fun f=>f.map (fun p=>94*p.1+p.2))
theorem pairCoverage : flattened.mergeSort (· ≤ ·)=List.range (94*94):=by
  apply packedCoverage long fib longSize fibSize (longWords ▸ distinctEnumeration 10) totalPairs noFiberRepetitions
  intro k hk
  have h := eachLabel ⟨k,hk⟩
  have e : checkPerm long[k]! long orb[k]! = true ∧ (fib[k]!).all (fun p=>p.1<94 && p.2<94 && decide (reduced long[p.1]! long[p.2]! = long[k]!))=true:=by simpa only [checkIndex,Bool.and_eq_true] using h
  exact readFiber 94 (fun i=>long[i]!) k fib[k]! e.2
#print axioms pairCoverage
end WordTopology
