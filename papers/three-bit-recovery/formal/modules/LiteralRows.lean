import Lean.Elab.Term
import CoefficientChecks

namespace Recovery.CoeffKernel
open Lean Elab Term Meta

 
elab "pairRow% " s:str : term => do
  let text := s.getString
  let mut row : List Expr := []
  for token in text.splitOn ";" do
    if token != "" then
      let [a,b] := token.splitOn "," | throwError "bad pair"
      let some x := a.toInt? | throwError "bad first integer"
      let some y := b.toInt? | throwError "bad second integer"
      row := toExpr (x,y) :: row
  let tp := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Int) (mkConst ``Int)
  let ls ← mkListLit tp row.reverse
  return mkApp2 (mkConst ``List.toArray [.zero]) tp ls

end Recovery.CoeffKernel
