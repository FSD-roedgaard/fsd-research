import CoveringLift
import CompileCover

namespace C03PhysicalLift
open C01 C02Compile HammingUpper
open scoped BigOperators

/-- Construct the syndrome map directly from its physical column list. -/
noncomputable def checkMap {m : Nat} {A : Type} [AddCommGroup A] [Module F A]
    (columns : Fin m → A) : (Fin m → F) →ₗ[F] A :=
  ∑ i, (LinearMap.proj i : (Fin m → F) →ₗ[F] F).smulRight (columns i)

theorem checkMap_apply {m : Nat} {A : Type} [AddCommGroup A] [Module F A]
    (columns : Fin m → A) (w : Fin m → F) :
    checkMap columns w = ∑ i, w i • columns i := by
  simp [checkMap,LinearMap.sum_apply]

theorem embed_syndrome {m k : Nat} {A : Type} [AddCommGroup A] [Module F A]
    (columns : Fin m → A) (rep : ∀ y : A, ∃ p : Fin k ↪ Fin m, ∑ i, columns (p i) = y) :
    feasible m k (m - Module.finrank F A) := by
  classical
  apply C03Compile.syndrome_compile (checkMap columns)
  intro y
  obtain ⟨p,hp⟩ := rep y
  let S := Finset.univ.map p
  refine ⟨S,by simp [S],?_⟩
  rw [checkMap_apply]
  simp only [ite_smul,one_smul,zero_smul]
  rw [← Finset.sum_filter]
  simpa [S] using hp

/-- End-to-end physical circuit consequence of the field lift. Each distinct
    position is a raw product that may occur in the repair set. -/
theorem compile_lift {I A K : Type} [Fintype I] [Fintype K]
    [AddCommGroup A] [Module F A] [Field K] [Module F K] {k : Nat}
    (h : I → A) (loc : (I ⊕ Fin k) ↪ K)
    (rep : ∀ u : A, ∃ s : Finset I, s.card ≤ k ∧ ∑ i ∈ s, h i = u) :
    let m := (Fintype.card I + k) * Fintype.card K
    feasible m k (m - Module.finrank F (A × (Fin k → K))) := by
  classical
  let J := (I ⊕ Fin k) × K
  let m := (Fintype.card I + k) * Fintype.card K
  let e : J ≃ Fin m := Fintype.equivOfCardEq (by simp [m,J])
  let col (j : J) : A × (Fin k → K) :=
    (Sum.elim h (fun _ => 0) j.1, fun t => loc j.1 ^ (t:Nat) * j.2)
  apply embed_syndrome (m:=m) (fun i => col (e.symm i))
  rintro ⟨u,y⟩
  obtain ⟨p,hp,hy⟩ := C03Cover.lifted_syndrome h loc rep u y
  refine ⟨p.trans e.toEmbedding,?_⟩
  change (∑ i, col (e.symm (e (p i)))) = _
  simp only [e.symm_apply_apply]
  apply Prod.ext
  · simpa [col,Prod.fst_sum] using hp
  · funext j; simpa [col,Prod.snd_sum,Finset.sum_apply] using hy j

theorem compile_lift_dimensions {I A K : Type} [Fintype I] [Fintype K]
    [AddCommGroup A] [Module F A] [Field K] [Module F K]
    [Module.Finite F A] [Module.Finite F K] {k : Nat}
    (h : I → A) (loc : (I ⊕ Fin k) ↪ K)
    (rep : ∀ u : A, ∃ s : Finset I, s.card ≤ k ∧ ∑ i ∈ s, h i = u) :
    let m := (Fintype.card I + k) * Fintype.card K
    feasible m k (m - (Module.finrank F A + k * Module.finrank F K)) := by
  simpa [Module.finrank_pi_fintype] using compile_lift h loc rep

#print axioms compile_lift_dimensions
#print axioms embed_syndrome
#print axioms compile_lift
end C03PhysicalLift
