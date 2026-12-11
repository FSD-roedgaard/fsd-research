import RowBridge
import EndS
import EndQ
import HighS
import HighQ
import LowS
import LowQ

noncomputable section
open Recovery.Quadratic Recovery.FiniteData Recovery.Data
open scoped ComplexOrder
namespace Recovery.CertifiedGram
set_option maxRecDepth 100000
set_option maxHeartbeats 0

section
open Recovery.Kernel.EndS
theorem EndSPSD : Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw r g i.val j.val:ℂ)) :=
  checkedGramPSD r D m 75 g l (by decide +kernel) (by decide +kernel) (by
    intro i
    fin_cases i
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
    · exact row74)
#print axioms EndSPSD
end

section
open Recovery.Kernel.EndQ
theorem EndQPSD : Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw r g i.val j.val:ℂ)) :=
  checkedGramPSD r D m 89 g l (by decide +kernel) (by decide +kernel) allRows
#print axioms EndQPSD
end

section
open Recovery.Kernel.HighS
theorem HighSPSD : Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw r g i.val j.val:ℂ)) :=
  checkedGramPSD r D m 72 g l (by decide +kernel) (by decide +kernel) allRows
#print axioms HighSPSD
end

section
open Recovery.Kernel.HighQ
theorem HighQPSD : Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw r g i.val j.val:ℂ)) :=
  checkedGramPSD r D m 84 g l (by decide +kernel) (by decide +kernel) allRows
#print axioms HighQPSD
end

section
open Recovery.Kernel.LowS
theorem LowSPSD : Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw r g i.val j.val:ℂ)) :=
  checkedGramPSD r D m 80 g l (by decide +kernel) (by decide +kernel) allRows
#print axioms LowSPSD
end

section
open Recovery.Kernel.LowQ
theorem LowQPSD : Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw r g i.val j.val:ℂ)) :=
  checkedGramPSD r D m 84 g l (by decide +kernel) (by decide +kernel) allRows
#print axioms LowQPSD
end

end Recovery.CertifiedGram
