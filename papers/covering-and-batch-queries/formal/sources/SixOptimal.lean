import Cutoff
import FiveBridge
import CanonicalPure

namespace C03.SixOptimal
open C01 C03.Actual C03.SixFromFive C03.ExactModel

/-- Every affine level of a five-pair parity of weight at least two
forbids a one-cell one-AND answer to the complete query family. -/
theorem five_level : FiveLevel := by
  apply C03FiveBridge.five_from_canonical
  intro w s e lo hi hs h full
  apply C03PureFive.canonical_no_helper w s e lo hi hs h
  intro q hq
  exact full ⟨q,hq⟩

/-- The functions p,q,r are wholly arbitrary functions of the twelve raw
bits. The operational Budget includes affine circuits and arbitrary use of
the stored bits at the inputs and output of the fresh AND. -/
theorem three_cells_require_two (p q r : X → Bool) :
    ¬∀ c : Cube 6, Budget (withCache (Aff 12) [p,q,r]) 1 (pairQ 6 c) :=
  (exact_frontier five_level).1 p q r

/-- Both upper bounds use the same operational semantics as the lower bound. -/
theorem six_product_frontier :
    (∀ p q r : X → Bool, ¬∀ c : Cube 6, Budget (withCache (Aff 12) [p,q,r]) 1 (pairQ 6 c)) ∧
    (∀ c : Cube 6, Budget (space (m:=6) two) 2 (pairQ 6 c)) ∧
    (∀ c : Cube 6, Budget (space (m:=6) four) 1 (pairQ 6 c)) :=
  exact_frontier five_level

theorem all_lengths_three_cells (m : Nat) : C03.Cutoff.Feasible m ↔ m ≤ 5 :=
  C03.Cutoff.cutoff_from_five five_level m

#print axioms all_lengths_three_cells
#print axioms five_level
#print axioms three_cells_require_two
#print axioms six_product_frontier
end C03.SixOptimal
