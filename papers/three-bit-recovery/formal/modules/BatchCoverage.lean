import CoefficientChecks
namespace Recovery.CoeffKernel
theorem cover3070 (p : Nat → Bool)
    (h : ∀ b : Fin 24, (List.range (min 128 (3070-b.val*128))).all
      (fun k => p (b.val*128+k)) = true) (i : Fin 3070) : p i.val = true := by
  let b : Fin 24 := ⟨i.val/128,by have := i.isLt; omega⟩
  have hh := List.all_eq_true.mp (h b)
  have hi := i.isLt
  have hv : i.val%128 < min 128 (3070-b.val*128) := by
    dsimp [b]; omega
  have out := hh (i.val%128) (List.mem_range.mpr hv)
  have sum : b.val*128 + i.val%128 = i.val := by dsimp [b]; omega
  rwa [sum] at out
#print axioms cover3070
end Recovery.CoeffKernel
