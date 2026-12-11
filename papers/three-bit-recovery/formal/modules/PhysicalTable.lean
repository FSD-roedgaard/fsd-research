import FieldConclusion
import TopologyAdapter

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery.FiberBridge
open Recovery Recovery.CoeffKernel Recovery.Quadratic Recovery.TopologyAdapter

 
theorem normalizedGram {H : Type*} [Fintype H] [DecidableEq H] (A:Mat H)
    (pa:A.PosSemidef) (t:ℝ) (pt:0≤t) : ((t:ℂ) • A).PosSemidef := by
  let U := pa.1.eigenvectorUnitary
  let x := pa.1.eigenvalues
  have h : rep U x=A := spectralRep pa.1
  rw [←h,←rep_scale]
  exact (rep_pos_iff _ _).mpr (fun i=>mul_nonneg pt ((rep_pos_iff _ _).mp (h ▸ pa) i))

theorem list_to_fin [Inhabited α] [AddCommMonoid M] (l:List α) (m:ℕ) (sz:l.length=m) (f:α→M) :
    (l.map f).sum=∑i:Fin m,f l[i.val]! := by
  subst m
  have t:List.ofFn (fun i:Fin l.length=>f l[i.val]!)=l.map f := by
    apply List.ext_getElem (by simp);intro j hj hj'
    have hjl:j<l.length:=by simpa using hj'
    simp [getElem!_pos l j hjl]
  rw [←t,List.sum_ofFn]

theorem table_scale (keys:List ℕ) (w:ℕ→List I) (f:ℕ→ℂ) (t:ℂ) :
    tablePolynomial keys w (fun k=>t*f k)=t • tablePolynomial keys w f := by
  induction keys with
  | nil => simp [tablePolynomial]
  | cons k keys ih =>
    change Finsupp.single _ _+tablePolynomial keys w (fun a=>t*f a)=t • (Finsupp.single _ _+tablePolynomial keys w f)
    rw [smul_add,←ih,Finsupp.smul_single];rfl

theorem normalizedOrbit {H : Type*} [Fintype H] [DecidableEq H]
    (O : Fin 3 → Mat H) (herm:∀i,(O i).IsHermitian) (sq:∀i,O i*O i=1)
    (n d:ℕ) (den:ℤ) (hd:0<den) (keys:List ℕ) (fib:ℕ→List (ℕ×ℕ))
    (words : ℕ→List ℕ) (letter:ℕ→Fin 3) (back:Fin 6→ℕ→Fin 3)
    (orb:ℕ→List ℕ) (size:∀k∈keys,(orb k).length=6)
    (hs:Rows) (c:Array ZPair)
    (complete:(keys.flatMap fib).Perm (allPairs n))
    (grouped:∀k∈keys,∀p∈fib k,reduced (words p.1) (words p.2)=words k)
    (values:∀k∈keys,basic hs (fib k)=c[k]!)
    (perm:∀r:Fin 6,(keys.map (fun k=>(orb k)[r.val]!)).Perm keys)
    (inv:∀(r:Fin 6) k, k∈keys → (words ((orb k)[r.val]!)).map (back r)=(words k).map letter)
    (pos:(show Mat (Fin n) from fun i j=>((value d (hs[i.val]!)[j.val]!):ℂ)).PosSemidef) :
    (evaluate O (tablePolynomial keys (fun k=>(words k).map letter) (fun k=>normCoef d den (orb k) c))).PosSemidef := by
  let entry:=fun p:ℕ×ℕ => ((value d (hs[p.1]!)[p.2]!):ℂ)
  let coef:=fun i:ℕ => ((value d c[i]!):ℂ)
  have v (k:ℕ) (hk:k∈keys):coef k=((fib k).map entry).sum:=by
    dsimp [coef,entry]
    rw [←values k hk,basic_value]
    induction fib k with
    | nil=>simp
    | cons a l ih=>simp [ih]
  have un:=table_orbit_positive O herm sq n keys fib words letter back (fun r k=>(orb k)[r.val]!) entry coef complete grouped v perm inv pos
  let t:ℝ:=(6*(den:ℝ))⁻¹
  have ht:0≤t:=by dsimp [t]; positivity
  have pp:=normalizedGram _ un t ht
  rw [←map_smul,←table_scale] at pp
  convert pp using 1
  apply congrArg (evaluate O)
  unfold tablePolynomial
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  apply congrArg (Finsupp.single _)
  change normCoef d den (orb k) c = (t:ℂ) * ∑r:Fin 6,coef ((orb k)[r.val]!)
  unfold normCoef
  rw [list_to_fin (orb k) 6 (size _ hk)]
  simp [coef,t,div_eq_inv_mul]

#print axioms normalizedOrbit
end Recovery.FiberBridge
