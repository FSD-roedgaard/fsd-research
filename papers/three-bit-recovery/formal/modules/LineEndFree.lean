import LineEndFreeBlock0
import LineEndFreeBlock1
import LineEndFreeBlock2
import LineEndFreeBlock3
import LineEndFreeBlock4
import LineEndFreeBlock5
import BatchCoverage
open Recovery.CoeffKernel
namespace LineEndFree
theorem allWords (i:Fin 3070) : checked i.val=true := by
  apply cover3070
  intro b; fin_cases b
  · exact word0
  · exact word128
  · exact word256
  · exact word384
  · exact word512
  · exact word640
  · exact word768
  · exact word896
  · exact word1024
  · exact word1152
  · exact word1280
  · exact word1408
  · exact word1536
  · exact word1664
  · exact word1792
  · exact word1920
  · exact word2048
  · exact word2176
  · exact word2304
  · exact word2432
  · exact word2560
  · exact word2688
  · exact word2816
  · exact word2944
#print axioms allWords
end LineEndFree
