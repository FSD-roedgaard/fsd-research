import FiberBridge

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery.FiberBridge
open Recovery

 
theorem tableSound {r:ℕ} {H:Type*} [Fintype H] [DecidableEq H]
    (keys:List ℕ) (w:ℕ→List (Fin r)) (f h:ℕ→ℂ) (α:ℝ) (v:Fin r→ℝ)
    (uniq:(keys.map w).Nodup) (empty:[]∈keys.map w) (short:∀i:Fin r,[i]∈keys.map w)
    (normal:∀k∈keys, oddSet (w k)=∅ → (Fintype.card (Word r):ℂ)*f k=
      (Finsupp.single [] 1:Polynomial (Fin r)) (w k))
    (diff:∀k∈keys, f k-h k =
      (Finsupp.single [] (α:ℂ)+∑i,Finsupp.single [i] (v i:ℂ):Polynomial (Fin r)) (w k))
    (pos:∀O:Fin r→Mat H, (∀i,(O i).IsHermitian ∧ O i*O i=1) →
      (evaluate O (tablePolynomial keys w f)).PosSemidef ∧ (evaluate O (tablePolynomial keys w h)).PosSemidef)
    (A:Word r→Mat H) (ha:physical A) :
    ∃ (O:Fin r→Mat H) (M:POVM (Word r) H),
      (∀i,observable (O i) ∧ ∀ P,observable P → bias (fun x:Word r=>digit (x i)) A P≤
        bias (fun x:Word r=>digit (x i)) A (O i)) ∧ (∀N:POVM (Word r) H,score A N≤score A M) ∧
      α+(∑i,v i*bias (fun x:Word r=>digit (x i)) A (O i))≤score A M := by
  apply signedUpper (tablePolynomial keys w f) (tablePolynomial keys w h) α v _ _ pos A ha
  · intro z hz
    by_cases mem:z∈keys.map w
    · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp mem
      rw [table_at_key keys w f uniq k hk]
      exact normal k hk hz
    · have ne:[]≠z:=fun e=>mem (e ▸ empty)
      rw [table_outside keys w f z mem,mul_zero,Finsupp.single_eq_of_ne ne]
  · ext z
    rw [Finsupp.sub_apply]
    by_cases mem:z∈keys.map w
    · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp mem
      rw [table_at_key keys w f uniq k hk,table_at_key keys w h uniq k hk]
      exact diff k hk
    · have ne:[]≠z:=fun e=>mem (e ▸ empty)
      have ni (i:Fin r):[i]≠z:=fun e=>mem (e ▸ short i)
      simp [table_outside keys w f z mem,table_outside keys w h z mem,
        Finsupp.finset_sum_apply,Finsupp.single_eq_of_ne ne,Finsupp.single_eq_of_ne (ni _)]

#print axioms tableSound
end Recovery.FiberBridge
