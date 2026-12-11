import OperationalFrontier

 
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords
variable {n : Type*} [Fintype n] [DecidableEq n]

def dFirst (pp mm pm mp : Mat n) := pp-mm+pm-mp
def dSecond (pp mm pm mp : Mat n) := pp-mm-pm+mp

structure FourPOVM (n : Type*) [Fintype n] [DecidableEq n] where
  pp : Mat n
  mm : Mat n
  pm : Mat n
  mp : Mat n
  p1 : pp.PosSemidef
  p2 : mm.PosSemidef
  p3 : pm.PosSemidef
  p4 : mp.PosSemidef
  total : pp+mm+(pm+mp)=1

def guess (Q : FourPOVM n) (pp mm pm mp : Mat n) :=
  ev Q.pp pp + ev Q.mm mm + ev Q.pm pm + ev Q.mp mp

 
theorem twoBitSupport (pp mm pm mp : Mat n) (hp : pp.PosSemidef) (hm : mm.PosSemidef)
    (hx : pm.PosSemidef) (hy : mp.PosSemidef)
    (tr1 : ev 1 pp + ev 1 mm + ev 1 pm + ev 1 mp = 1)
    (w v r a b : ℝ) (hw : 0≤w) (hv : 0≤v) (hwv : w+v=1) (hr : 0≤r)
    (hr2 : r^2=w^2+v^2) (hb : 0≤b)
    (h1 : a+b≤1) (h2 : 2*a+2*r*b≤1) (h3 : 3*a+b≤1) (h4 : 4*a≤1) :
    ∃ Q : FourPOVM n, ∀ O T : Mat n,
      ((1:Mat n)-O).PosSemidef → ((1:Mat n)+O).PosSemidef →
      ((1:Mat n)-T).PosSemidef → ((1:Mat n)+T).PosSemidef →
      a + b*(w*ev O (dFirst pp mm pm mp) + v*ev T (dSecond pp mm pm mp)) ≤
        guess Q pp mm pm mp := by
  have hf : (dFirst pp mm pm mp).IsHermitian := (((hp.1.sub hm.1).add hx.1).sub hy.1)
  have hs : (dSecond pp mm pm mp).IsHermitian := (((hp.1.sub hm.1).sub hx.1).add hy.1)
  obtain ⟨A,hA,hAA,_,_,optA⟩ := optimalSign _ hf
  obtain ⟨B,hB,hBB,_,_,optB⟩ := optimalSign _ hs
  obtain ⟨Q⟩ := biasedQueryPOVM A B hA hB hAA hBB w v r a b hw hv hwv hr hr2 hb h1 h2 h3 h4
  refine ⟨⟨Q.A,Q.B,Q.C,Q.D,Q.posA,Q.posB,Q.posC,Q.posD,Q.complete⟩,?_⟩
  intro O T o1 o2 t1 t2
  have mono := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (optA O o1 o2) hw)
      (mul_le_mul_of_nonneg_left (optB T t1 t2) hv)) hb
  apply le_trans (add_le_add_left mono a)
  change a + b*(w*ev A _ + v*ev B _) ≤ ev Q.A pp+ev Q.B mm+ev Q.C pm+ev Q.D mp
  have l1 := ev_le_of_dom Q.domA hp
  have l2 := ev_le_of_dom Q.domB hm
  have l3 := ev_le_of_dom Q.domC hx
  have l4 := ev_le_of_dom Q.domD hy
  simp only [plusQuery, minusQuery, ev_add, ev_sub, ev_scale] at l1 l2 l3 l4
  simp only [dFirst,dSecond,ev_add_right,ev_sub_right]
  have normalized := congrArg (fun x : ℝ => a*x) tr1
  dsimp only at normalized
  linarith only [normalized,l1,l2,l3,l4]

#print axioms twoBitSupport
end FiniteRecords
