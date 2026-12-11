import PolarObstructions
import PolarSamples

namespace C03PolarTransport
open C01 C03Residual C03PolarSamples

theorem diag_eq (q : Nat) (i j : Fin 11) :
    b (diagBit q i j) = C03Polar.diag q i j := by
  simp [C03Polar.diag,diagBit,b]

theorem peg_eq : ∀ (w : Fin 6) (i j : Fin 11), 2 < w.val →
    b (peg w.val i j) = C03Polar.diag (2^w.val-1) i j := by decide

def spill (q : Nat) (a b' c d : Cube 11) :=
  pval a b' c d 0 5 + b (diagBit q 0 5)

theorem transport2 {s e} (cert : Certificate 2 s e 29) (a b' c d f : Cube 11)
    (h : TwoRaw 2 s e 29 a b' c d f) :
    C03Polar.Outside (av 10 a) (av 10 b') (av 10 c) (av 10 d) := by
  intro i j ij hi outi outj
  have hv := eq_certificate cert a b' c d f h i j (by simp [rel,ij,hi,outi,outj])
  have hz : b (peg 2 i j) = 0 := by simp [b,peg]
  simpa only [pval,wedge,C03Polar.alt,hz,mul_zero,add_zero,diag_eq] using hv

theorem transport {w s e q} (lo : 2 < w) (hi : w≤5) (cert : Certificate w s e q)
    (a b' c d f : Cube 11) (h : TwoRaw w s e q a b' c d f) :
    C03Polar.Relation q (2^w-1) (spill q a b' c d) (av 10 a) (av 10 b') (av 10 c) (av 10 d) := by
  intro i j ij hj
  have hv := eq_certificate cert a b' c d f h i j (by simp [rel,ij,hj,lo])
  have hp := peg_eq ⟨w,by omega⟩ i j lo
  change b (peg w i j) = C03Polar.diag (2^w-1) i j at hp
  simpa only [spill,pval,wedge,C03Polar.alt,diag_eq,hp] using hv

theorem raw2 {s e} (cert : Certificate 2 s e 29) (a b' c d f : Cube 11)
    (h : TwoRaw 2 s e 29 a b' c d f) : False :=
  C03Polar.bad2 _ _ _ _ (transport2 cert a b' c d f h)

theorem raw3 {s e} (cert : Certificate 3 s e 27) (a b' c d f : Cube 11)
    (h : TwoRaw 3 s e 27 a b' c d f) : False :=
  C03Polar.bad3 _ _ _ _ _ (transport (by decide) (by decide) cert a b' c d f h)

theorem raw4 {s e} (cert : Certificate 4 s e 22) (a b' c d f : Cube 11)
    (h : TwoRaw 4 s e 22 a b' c d f) : False :=
  C03Polar.bad4 _ _ _ _ _ (transport (by decide) (by decide) cert a b' c d f h)

theorem raw5 {s e} (cert6 : Certificate 5 s e 6) (cert9 : Certificate 5 s e 9)
    (a b' c d f u v g : Cube 11)
    (h : TwoRaw 5 s e 6 a b' c d f) (k : TwoRaw 5 s e 9 a b' u v g) : False :=
  C03Polar.bad5 _ _ _ _ _ _ _ _ (transport (by decide) (by decide) cert6 a b' c d f h)
    (transport (by decide) (by decide) cert9 a b' u v g k)

#print axioms raw2
#print axioms raw3
#print axioms raw4
#print axioms raw5
end C03PolarTransport
