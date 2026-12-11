import SparseGram
import CertificateGramPos
import CoeffEndQ

noncomputable section
open Recovery.Quadratic Recovery.CoeffKernel Recovery.CertifiedGram
open scoped ComplexOrder
namespace Recovery.WordGram
open CoeffEndQ
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem EndQPositive : Matrix.PosSemidef (n:=Fin 94)
    (fun i j=>((value rad (hs[i.val]!)[j.val]!):ℂ)) := by
  exact checkedCompressedPSD rad 94 g col mid hs EndQPSD
    (by decide +kernel) colBounds rowsOK

#print axioms EndQPositive
end Recovery.WordGram
