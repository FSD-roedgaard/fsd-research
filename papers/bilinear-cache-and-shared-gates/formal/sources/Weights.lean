import Frontier
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

namespace C04Geometry
open scoped BigOperators
open Submodule
set_option linter.unusedSectionVars false
variable {F I V : Type*} [Field F] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]

def words (C : I → V) : Module.Dual F V →ₗ[F] Raw I F where
  toFun l := fun i => l (C i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def supported (C : I → V) (J : Finset I) : Submodule F (Raw I F) :=
  (puncture (F:=F) C J).dualAnnihilator.map (words C)

theorem annihilates_iff (C : I → V) (J : Finset I) (l : Module.Dual F V) :
    l ∈ (puncture (F:=F) C J).dualAnnihilator ↔ ∀ i ∉ J, l (C i)=0 := by
  change l ∈ (↑((span F (C '' (↑(Jᶜ) : Set I))).dualAnnihilator) : Set (Module.Dual F V)) ↔ _
  rw [coe_dualAnnihilator_span]
  change ((C '' (↑(Jᶜ) : Set I)) ⊆ LinearMap.ker l) ↔ _
  constructor
  · exact fun h i hi => h ⟨i,by simpa using hi,rfl⟩
  · intro h _ hm
    obtain ⟨i,hi,rfl⟩ := hm
    exact h i (by simpa using hi)

theorem supported_iff (C : I → V) (J : Finset I) (w : Raw I F) :
    w ∈ supported (F:=F) C J ↔ w ∈ LinearMap.range (words (F:=F) C) ∧ ∀ i ∉ J, w i=0 := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨⟨l,rfl⟩,(annihilates_iff C J _).mp hl⟩
  · rintro ⟨⟨l,rfl⟩,h⟩
    exact ⟨l,(annihilates_iff C J _).mpr h,rfl⟩

theorem weight_rank (C : I → V) (full : span F (Set.range C) = ⊤) (J : Finset I) :
    Module.finrank F (puncture (F:=F) C J) +
      Module.finrank F (supported (F:=F) C J) = Module.finrank F V := by
  have hinj : Function.Injective (words (F:=F) C) := by
    intro l m he
    apply LinearMap.ext
    intro v
    have heq : span F (Set.range C) ≤ LinearMap.ker (l-m) := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact sub_eq_zero.mpr (congrFun he j)
    have hv := heq (show v ∈ span F (Set.range C) by rw [full]; trivial)
    exact sub_eq_zero.mp hv
  let A := (puncture (F:=F) C J).dualAnnihilator
  have heq := (Submodule.equivMapOfInjective (words (F:=F) C) hinj A).finrank_eq
  change Module.finrank F (puncture (F:=F) C J) + Module.finrank F (A.map _) = _
  rw [← heq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

theorem generalized_weights (f : I → F → F) (hf : ∀ i, ∃ u v, f i u ≠ f i v)
    (C : I → V) (full : span F (Set.range C) = ⊤) (r s : ℕ) :
    Guaranteed f C r s ↔ ∀ J : Finset I, J.card ≤ r →
      s + Module.finrank F (supported (F:=F) C J) ≤ Module.finrank F V := by
  rw [exact_frontier f hf C r s]
  constructor
  · intro h J hJ
    rw [← weight_rank C full J]
    exact Nat.add_le_add_right (h J hJ) _
  · intro h J hJ
    have h' := h J hJ
    rw [← weight_rank C full J] at h'
    exact Nat.le_of_add_le_add_right h'

def images (f : I → F → F) (C : I → V) (eqs : List (Eqn I F)) (a b : Raw I F)
    (E : Raw I F →ₗ[F] V) (g : Raw I F → V) : Set V :=
  {w | ∃ x y, holds eqs a b x y ∧ output f C E g x y = w}

def SizeGuarantee [Fintype F] (f : I → F → F) (C : I → V) (r n : ℕ) : Prop :=
  ∀ eqs : List (Eqn I F), eqs.length ≤ r → ∀ (a b : Raw I F) (E : Raw I F →ₗ[F] V)
    (g : Raw I F → V), n ≤ Nat.card (images f C eqs a b E g)

theorem exact_image_size [Fintype F] [Fintype V] (f : I → F → F)
    (hf : ∀ i, ∃ u v, f i u ≠ f i v) (C : I → V) (r n : ℕ) :
    SizeGuarantee f C r n ↔ ∀ J : Finset I, J.card ≤ r →
      n ≤ Fintype.card F ^ Module.finrank F (puncture (F:=F) C J) := by
  classical
  constructor
  · intro h J hJ
    let E : Raw I F →ₗ[F] V := -(yLinear f C 0 0)
    let A := images f C (selectors J) 0 0 E (fun _ => 0)
    have hA : A ⊆ puncture (F:=F) C J := by
      rintro _ ⟨x,y,hs,rfl⟩
      exact erased_mem f C J (selectors_zero J hs)
    have hh := h (selectors J) (by simpa [selectors] using hJ) 0 0 E (fun _ => 0)
    apply hh.trans
    rw [← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank (K:=F) (V:=puncture (F:=F) C J)]
    exact Nat.card_le_card_of_injective (Set.inclusion hA) (Set.inclusion_injective _)
  · intro h eqs hlen a b E g
    obtain ⟨J,hJ,hv⟩ := affine_flat_survival eqs a b f hf C E g
    obtain ⟨S,hS,hi,hd⟩ := dim_basis (F:=F) C J
    obtain ⟨x,w,L,hinj,hs⟩ := hv S hS hi
    apply (h J (hJ.trans hlen)).trans
    rw [← hd]
    let φ (t : S → F) : images f C eqs a b E g :=
      ⟨w+L t, by obtain ⟨y,hm,he⟩ := hs t; exact ⟨x,y,hm,he⟩⟩
    have bound := Nat.card_le_card_of_injective φ (show Function.Injective φ from
      fun t u he => hinj (add_left_cancel (congrArg Subtype.val he)))
    simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using bound

#print axioms generalized_weights
#print axioms exact_image_size
end C04Geometry
