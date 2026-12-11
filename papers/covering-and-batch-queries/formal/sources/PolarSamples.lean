import PolarCore
namespace C03PolarSamples
open C01 C03FiveFormal C03Residual
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def pval (a b' c d : Cube 11) (i j : I) : F := wedge a b' i j + wedge c d i j

private theorem remove : ∀ x r c d : F, ∀ s : Bool,
    x+r*b s=c+b s*d → x=c+(r+d)*b s := by decide

theorem eq_certificate {w s e q} (S : Certificate w s e q) (a b' c d f : Cube 11)
    (h : TwoRaw w s e q a b' c d f) (i j : I) (rr : rel w i j = true) :
    pval a b' c d i j =
      b (diagBit q i j) + (pval a b' c d 0 5 + b (diagBit q 0 5)) * b (peg w i j) := by
  have hz := sample a b' c d f h _ (S.levelOK i j)
  rw [show rows (S.picks i j) = baseRow w i j from funext (fun k => funext (S.rowOK i j rr k)),
    S.valueOK i j rr] at hz
  have indices : i < j ∧ j.val < 10 ∧ (2 < w ∨ (2 ≤ i.val % 5 ∧ 2 ≤ j.val % 5)) := by simpa only [rel,decide_eq_true_eq] using rr
  have ilt : i.val < j.val := indices.1
  have jlt : j.val < 10 := indices.2.1
  have hi : i ≠ 10 := by intro eq; subst i; change 10 < j.val at ilt; omega
  have hj : j ≠ 10 := by intro eq; subst j; exact (by decide : ¬ (10 < 10)) jlt
  have evij := at_edge a b' c d f i j hi hj
  have ev05 := at_edge a b' c d f 0 5 (by decide) (by decide)
  apply remove
  calc
    _ = value a b' c d f (baseRow w i j) := by
      cases hp : peg w i j
      · rw [baseRow,hp,show b false = 0 from rfl,mul_zero,add_zero]
        exact evij.symm
      · rw [baseRow,hp,show b true = 1 from rfl,mul_one]
        change _ = value a b' c d f (rx (edge i j) (edge 0 5))
        rw [additive,evij,ev05]
        rfl
    _ = _ := hz.trans (by rw [b_xor,b_and])
#print axioms eq_certificate
end C03PolarSamples
