import FlagBlocks
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords.Flag
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure Ensemble (n : Type*) [Fintype n] [DecidableEq n] where
  pp : Mat n
  mm : Mat n
  pm : Mat n
  mp : Mat n
  p1 : pp.PosSemidef
  p2 : mm.PosSemidef
  p3 : pm.PosSemidef
  p4 : mp.PosSemidef
  mass : ev 1 pp+ev 1 mm+ev 1 pm+ev 1 mp=1

def word (S : Ensemble n) (Q : FourPOVM n) := guess Q S.pp S.mm S.pm S.mp
def bias (w v : ℝ) (S : Ensemble n) (O T : Mat n) :=
  w*ev O (dFirst S.pp S.mm S.pm S.mp) + v*ev T (dSecond S.pp S.mm S.pm S.mp)
structure Realizes (w v g d : ℝ) (S : Ensemble n) : Prop where
  wordMax : ∀ Q, word S Q≤d
  wordAtt : ∃ Q, word S Q=d
  biasMax : ∀ O T, Obs O → Obs T → bias w v S O T≤g
  biasAtt : ∃ O T, Obs O ∧ Obs T ∧ bias w v S O T=g

def blend (t : ℝ) (ht : 0≤t) (ht' : t≤1) (S : Ensemble n) (U : Ensemble m) : Ensemble (n⊕m) where
  pp := mix t S.pp U.pp
  mm := mix t S.mm U.mm
  pm := mix t S.pm U.pm
  mp := mix t S.mp U.mp
  p1 := bp (sc S.p1 ht) (sc U.p1 (by linarith))
  p2 := bp (sc S.p2 ht) (sc U.p2 (by linarith))
  p3 := bp (sc S.p3 ht) (sc U.p3 (by linarith))
  p4 := bp (sc S.p4 ht) (sc U.p4 (by linarith))
  mass := by
    simp only [evMix,leftOne,rightOne]
    linear_combination t*S.mass+(1-t)*U.mass

theorem wordBlend (t : ℝ) (ht : 0≤t) (ht' : t≤1) (S : Ensemble n) (U : Ensemble m)
    (Q : FourPOVM (n⊕m)) :
    word (blend t ht ht' S U) Q = t*word S (qLeft Q)+(1-t)*word U (qRight Q) := by
  simp only [word,guess,blend,qLeft,qRight,evMix]
  ring

theorem biasBlend (w v t : ℝ) (ht : 0≤t) (ht' : t≤1) (S : Ensemble n) (U : Ensemble m)
    (O T : Mat (n⊕m)) : bias w v (blend t ht ht' S U) O T =
      t*bias w v S (left O) (left T)+(1-t)*bias w v U (right O) (right T) := by
  simp only [bias,dFirst,dSecond,ev_add_right,ev_sub_right,blend,evMix]
  ring

 
theorem realizesBlend (t : ℝ) (ht : 0≤t) (ht' : t≤1) {S : Ensemble n} {U : Ensemble m}
    {w v g d h e : ℝ} (hs : Realizes w v g d S) (hu : Realizes w v h e U) :
    Realizes w v (t*g+(1-t)*h) (t*d+(1-t)*e) (blend t ht ht' S U) := by
  have t' : 0≤1-t := by linarith
  constructor
  · intro Q
    rw [wordBlend]
    exact add_le_add (mul_le_mul_of_nonneg_left (hs.wordMax _) ht)
      (mul_le_mul_of_nonneg_left (hu.wordMax _) t')
  · obtain ⟨P,hp⟩ := hs.wordAtt
    obtain ⟨Q,hq⟩ := hu.wordAtt
    refine ⟨qBoth P Q,?_⟩
    rw [wordBlend]
    change t*word S P+(1-t)*word U Q=_
    rw [hp,hq]
  · intro O T o p
    rw [biasBlend]
    exact add_le_add (mul_le_mul_of_nonneg_left (hs.biasMax _ _ (obsLeft o) (obsLeft p)) ht)
      (mul_le_mul_of_nonneg_left (hu.biasMax _ _ (obsRight o) (obsRight p)) t')
  · obtain ⟨O,T,o,p,hx⟩ := hs.biasAtt
    obtain ⟨Y,Z,y,z,hy⟩ := hu.biasAtt
    refine ⟨block O Y,block T Z,obsBoth o y,obsBoth p z,?_⟩
    rw [biasBlend,takeL,takeL,takeR,takeR,hx,hy]

#print axioms realizesBlend
end FiniteRecords.Flag
