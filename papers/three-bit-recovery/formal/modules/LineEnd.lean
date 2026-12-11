import CoeffEndS
import CoeffEndQ
import LineEndFree
open Recovery.Quadratic Recovery.CoeffKernel
namespace LineEnd
def checked (i:Nat) : Bool := checkWord true CoeffEndS.den WordTopology.long[i]! WordTopology.orb[i]! CoeffEndS.coef CoeffEndQ.coef
theorem word0 : (List.range 128).all (fun j=>checked (0+j))=true := LineEndFree.word0
theorem word128 : (List.range 128).all (fun j=>checked (128+j))=true := LineEndFree.word128
theorem word256 : (List.range 128).all (fun j=>checked (256+j))=true := LineEndFree.word256
theorem word384 : (List.range 128).all (fun j=>checked (384+j))=true := LineEndFree.word384
theorem word512 : (List.range 128).all (fun j=>checked (512+j))=true := LineEndFree.word512
theorem word640 : (List.range 128).all (fun j=>checked (640+j))=true := LineEndFree.word640
theorem word768 : (List.range 128).all (fun j=>checked (768+j))=true := LineEndFree.word768
theorem word896 : (List.range 128).all (fun j=>checked (896+j))=true := LineEndFree.word896
theorem word1024 : (List.range 128).all (fun j=>checked (1024+j))=true := LineEndFree.word1024
theorem word1152 : (List.range 128).all (fun j=>checked (1152+j))=true := LineEndFree.word1152
theorem word1280 : (List.range 128).all (fun j=>checked (1280+j))=true := LineEndFree.word1280
theorem word1408 : (List.range 128).all (fun j=>checked (1408+j))=true := LineEndFree.word1408
theorem word1536 : (List.range 128).all (fun j=>checked (1536+j))=true := LineEndFree.word1536
theorem word1664 : (List.range 128).all (fun j=>checked (1664+j))=true := LineEndFree.word1664
theorem word1792 : (List.range 128).all (fun j=>checked (1792+j))=true := LineEndFree.word1792
theorem word1920 : (List.range 128).all (fun j=>checked (1920+j))=true := LineEndFree.word1920
theorem word2048 : (List.range 128).all (fun j=>checked (2048+j))=true := LineEndFree.word2048
theorem word2176 : (List.range 128).all (fun j=>checked (2176+j))=true := LineEndFree.word2176
theorem word2304 : (List.range 128).all (fun j=>checked (2304+j))=true := LineEndFree.word2304
theorem word2432 : (List.range 128).all (fun j=>checked (2432+j))=true := LineEndFree.word2432
theorem word2560 : (List.range 128).all (fun j=>checked (2560+j))=true := LineEndFree.word2560
theorem word2688 : (List.range 128).all (fun j=>checked (2688+j))=true := LineEndFree.word2688
theorem word2816 : (List.range 128).all (fun j=>checked (2816+j))=true := LineEndFree.word2816
theorem word2944 : (List.range 126).all (fun j=>checked (2944+j))=true := LineEndFree.word2944
theorem allWords (i:Fin 3070) : checked i.val=true := LineEndFree.allWords i
#print axioms allWords
end LineEnd
