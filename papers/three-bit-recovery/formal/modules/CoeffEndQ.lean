import CoeffEndQRows0
import CoeffEndQRows8
import CoeffEndQRows16
import CoeffEndQRows24
import CoeffEndQRows32
import CoeffEndQRows40
import CoeffEndQRows48
import CoeffEndQRows56
import CoeffEndQRows64
import CoeffEndQRows72
import CoeffEndQRows80
import CoeffEndQRows88
import FreeEndQ
open Recovery.Quadratic Recovery.CoeffKernel
namespace CoeffEndQ
set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem rowsOK : ∀ i : Fin 94, rowOK i.val=true := by
  intro i; fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
def coeffOK (i:Nat) : Bool := decide (basic hs WordTopology.fib[i]! = coef[i]!)
theorem allFreeCoeff (i:Fin 3070) : coeffOK i.val=true := FreeEndQ.allFreeCoeff i
#print axioms rowsOK
#print axioms allFreeCoeff
end CoeffEndQ
