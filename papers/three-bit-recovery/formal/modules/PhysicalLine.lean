import PhysicalTable

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery.FiberBridge
open Recovery Recovery.CoeffKernel Recovery.Quadratic

structure IndexedTopology where
  n : ℕ
  keys : List ℕ
  words : ℕ → List ℕ
  letter : ℕ→Fin 3
  back : Fin 6→ℕ→Fin 3
  fib : ℕ→List (ℕ×ℕ)
  orb : ℕ→List ℕ
  size : ∀k∈keys,(orb k).length=6
  digits : ∀k∈keys, ((words k).map letter).map Fin.val=words k
  uniqueWords : (keys.map (fun k=>(words k).map letter)).Nodup
  empty : []∈keys.map (fun k=>(words k).map letter)
  short : ∀i:Fin 3,[i]∈keys.map (fun k=>(words k).map letter)
  complete : (keys.flatMap fib).Perm (allPairs n)
  grouped : ∀k∈keys,∀p∈fib k,reduced (words p.1) (words p.2)=words k
  perm : ∀r:Fin 6,(keys.map (fun k=>(orb k)[r.val]!)).Perm keys
  inverse : ∀(r:Fin 6) k,k∈keys → (words ((orb k)[r.val]!)).map (back r)=(words k).map letter

structure NumericGram (top:IndexedTopology) (d:ℕ) where
  hs : Rows
  coef : Array ZPair
  values : ∀k∈top.keys,basic hs (top.fib k)=coef[k]!
  positive : (show Mat (Fin top.n) from fun i j=>((value d (hs[i.val]!)[j.val]!):ℂ)).PosSemidef

 
theorem indexedCertificate {H:Type*} [Fintype H] [DecidableEq H] (top:IndexedTopology)
    (d:ℕ) (endpoint:Bool) (den:ℤ) (hd:0<den) (g q:NumericGram top d)
    (checks:∀k∈top.keys,checkWord endpoint den (top.words k) (top.orb k) g.coef q.coef=true)
    (A:Word 3→Mat H) (ha:physical A) :
    ∃ (O:Fin 3→Mat H) (M:POVM (Word 3) H),
      (∀i,observable (O i) ∧ ∀ P,observable P → bias (fun x:Word 3=>digit (x i)) A P≤
        bias (fun x:Word 3=>digit (x i)) A (O i)) ∧ (∀N:POVM (Word 3) H,score A N≤score A M) ∧
      scaledTarget d endpoint 0+(∑i,scaledTarget d endpoint 1*bias (fun x:Word 3=>digit (x i)) A (O i))≤score A M := by
  let W:=fun k=>(top.words k).map top.letter
  let c:=fun (a:NumericGram top d) k => normCoef d den (top.orb k) a.coef
  have f (k:ℕ) (hk:k∈top.keys) := fieldMatch d endpoint den hd (W k) (top.orb k) g.coef q.coef (by
    simpa [W,top.digits k hk] using checks k hk)
  apply tableSound top.keys W (c g) (c q) (scaledTarget d endpoint 0) (fun _=>scaledTarget d endpoint 1)
    top.uniqueWords top.empty top.short (fun k hk=>(f k hk).2) (fun k hk=>(f k hk).1) _ A ha
  intro O ho
  have pos (a:NumericGram top d) := normalizedOrbit O (fun i=>(ho i).1) (fun i=>(ho i).2)
    top.n d den hd top.keys top.fib top.words top.letter top.back top.orb top.size a.hs a.coef
    top.complete top.grouped a.values top.perm top.inverse a.positive
  exact ⟨pos g,pos q⟩

#print axioms indexedCertificate
end Recovery.FiberBridge
