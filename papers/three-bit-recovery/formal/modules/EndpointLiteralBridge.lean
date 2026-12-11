import EndpointDecision
import CompressedEndSData
import CompressedEndQData

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
set_option maxRecDepth 100000
namespace Recovery.EndpointDecision
open Recovery.FiberBridge Recovery.CoeffKernel Recovery.Quadratic

 
theorem actualUpper {H : Type*} [Fintype H] [DecidableEq H]
    (top : IndexedTopology)
    (hn : top.n = 94) (hk : top.keys = List.range 3070)
    (hw : ∀ i, top.words i = WordTopology.long[i]!)
    (hf : ∀ i, top.fib i = WordTopology.fib[i]!)
    (ho : ∀ i, top.orb i = WordTopology.orb[i]!)
    (snum : ∀ i : Fin 3070, basic CoeffEndS.hs WordTopology.fib[i.val]! = CoeffEndS.coef[i.val]!)
    (qnum : ∀ i : Fin 3070, basic CoeffEndQ.hs WordTopology.fib[i.val]! = CoeffEndQ.coef[i.val]!)
    (spos : Matrix.PosSemidef (n := Fin 94) (fun i j => ((value 6 (CoeffEndS.hs[i.val]!)[j.val]!):ℂ)))
    (qpos : Matrix.PosSemidef (n := Fin 94) (fun i j => ((value 6 (CoeffEndQ.hs[i.val]!)[j.val]!):ℂ)))
    (line : ∀ i : Fin 3070, checkWord true CoeffEndS.den WordTopology.long[i.val]! WordTopology.orb[i.val]!
      CoeffEndS.coef CoeffEndQ.coef = true)
    (A : Word 3 → Mat H) (ha : physical A) : bound A (3 + Real.sqrt 6) := by
  have transfer {n : ℕ} (hn' : n=94) (h : Rows)
      (pos : Matrix.PosSemidef (n:=Fin 94) (fun i j => ((value 6 (h[i.val]!)[j.val]!):ℂ))) :
      Matrix.PosSemidef (n:=Fin n) (fun i j => ((value 6 (h[i.val]!)[j.val]!):ℂ)) := by
    subst n; exact pos
  let g : NumericGram top 6 := {
    hs := CoeffEndS.hs
    coef := CoeffEndS.coef
    values := by
      intro i hi
      have u : i < 3070 := List.mem_range.mp (hk ▸ hi)
      rw [hf i]; exact snum ⟨i,u⟩
    positive := transfer hn _ spos }
  let q : NumericGram top 6 := {
    hs := CoeffEndQ.hs
    coef := CoeffEndQ.coef
    values := by
      intro i hi
      have u : i < 3070 := List.mem_range.mp (hk ▸ hi)
      rw [hf i]; exact qnum ⟨i,u⟩
    positive := transfer hn _ qpos }
  apply upperOfCertificate top CoeffEndS.den (by decide +kernel) g q _ A ha
  intro i hi
  have u : i < 3070 := List.mem_range.mp (hk ▸ hi)
  simpa only [hw,ho,g,q] using line ⟨i,u⟩

#print axioms actualUpper
end Recovery.EndpointDecision
