import SparseGram
import CertificateGramPos
import CoeffEndS

noncomputable section
open Recovery.Quadratic Recovery.CoeffKernel Recovery.CertifiedGram
open scoped ComplexOrder
namespace Recovery.WordGram
open CoeffEndS
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem EndSPositive : Matrix.PosSemidef (n:=Fin 94)
    (fun i j=>((value rad (hs[i.val]!)[j.val]!):ℂ)) := by
  exact checkedCompressedPSD rad 94 g col mid hs EndSPSD
    (by decide +kernel) colBounds rowsOK

#print axioms EndSPositive
end Recovery.WordGram
