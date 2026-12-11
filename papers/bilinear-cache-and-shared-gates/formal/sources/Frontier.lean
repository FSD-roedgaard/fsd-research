import Geometry
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace C04Geometry
open scoped BigOperators
open Submodule
set_option linter.unusedSectionVars false
variable {F I V : Type*} [Field F] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]

private theorem greedy_basis (T : Finset I) (C : I → V) :
    ∃ S : Finset I, S ⊆ T ∧ LinearIndepOn F C (S : Set I) ∧
    ∀ j ∈ T, C j ∈ span F (C '' (S : Set I)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨S,hs,hind,hspan⟩ := ih
    by_cases h : C i ∈ span F (C '' (S : Set I))
    · exact ⟨S,hs.trans (Finset.subset_insert _ _),hind,fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact hspan _ hj⟩
    · have hiS : i ∉ (S : Set I) := fun hm => hi (hs hm)
      refine ⟨insert i S,Finset.insert_subset_insert _ hs,?_,?_⟩
      · simpa [linearIndepOn_insert hiS] using And.intro hind h
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact subset_span ⟨j,Finset.mem_insert_self _ _,rfl⟩
        · exact Submodule.span_mono (Set.image_mono (show (S : Set I) ⊆ (↑(insert i S) : Set I) from
            fun j hj => Finset.mem_insert_of_mem hj)) (hspan _ hj)

def puncture (C : I → V) (J : Finset I) : Submodule F V := span F (C '' (↑(Jᶜ) : Set I))

theorem dim_basis (C : I → V) (J : Finset I) :
    ∃ S : Finset I, Disjoint S J ∧ LinearIndepOn F C (S : Set I) ∧
      S.card = Module.finrank F (puncture (F:=F) C J) := by
  classical
  obtain ⟨S,hs,hi,hgen⟩ := greedy_basis (F:=F) Jᶜ C
  have hspan : puncture (F:=F) C J = span F (C '' (S : Set I)) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact hgen _ hj
    · apply Submodule.span_mono
      exact Set.image_mono (show (S:Set I) ⊆ (↑(Jᶜ):Set I) from hs)
  refine ⟨S,Finset.disjoint_left.mpr (fun {_} hiS hj => (Finset.mem_compl.mp (hs hiS)) hj),hi,?_⟩
  rw [hspan, Set.image_eq_range, finrank_span_eq_card hi]
  exact (Fintype.card_coe S).symm

def Guaranteed (f : I → F → F) (C : I → V) (r s : ℕ) : Prop :=
  ∀ eqs : List (Eqn I F), eqs.length ≤ r → ∀ (a b : Raw I F) (E : Raw I F →ₗ[F] V)
      (g : Raw I F → V), ∃ (x : Raw I F) (w : V) (D : Submodule F V),
      s ≤ Module.finrank F D ∧ ∀ u ∈ D, ∃ y, holds eqs a b x y ∧ output f C E g x y = w+u

theorem lower_frontier (f : I → F → F) (hf : ∀ i, ∃ u v, f i u ≠ f i v)
    (C : I → V) {r s : ℕ} (h : ∀ J : Finset I, J.card ≤ r → s ≤ Module.finrank F (puncture (F:=F) C J)) :
    Guaranteed f C r s := by
  classical
  intro eqs hlen a b E g
  obtain ⟨J,hJ,hv⟩ := affine_flat_survival eqs a b f hf C E g
  obtain ⟨S,hS,hi,hd⟩ := dim_basis (F:=F) C J
  obtain ⟨x,w,L,hinj,hs⟩ := hv S hS hi
  refine ⟨x,w,LinearMap.range L,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_pi,Fintype.card_coe,hd]
    exact h J (hJ.trans hlen)
  · rintro _ ⟨t,rfl⟩
    exact hs t

noncomputable def selectors (J : Finset I) : List (Eqn I F) :=
  J.toList.map fun i => ((LinearMap.proj i : Row I F),0)

theorem selectors_zero (J : Finset I) {x y : Raw I F} (h : holds (selectors J) 0 0 x y) :
    ∀ i ∈ J, x i = 0 := by
  intro i hi
  have hh := h ((LinearMap.proj i : Row I F),0) (List.mem_map.mpr ⟨i,by simpa using hi,rfl⟩)
  simpa using hh

theorem erased_mem (f : I → F → F) (C : I → V) (J : Finset I) {x y : Raw I F}
    (hx : ∀ i ∈ J, x i = 0) :
    output f C (-(yLinear f C 0 0)) (fun _ => 0) x y ∈ puncture (F:=F) C J := by
  classical
  have eq : output f C (-(yLinear f C 0 0)) (fun _ => 0) x y =
      ∑ i, (y i * (f i (x i)-f i 0)) • C i := by
    simp [output,yLinear,mul_sub,sub_smul,smul_smul,Finset.sum_sub_distrib]
    abel
  rw [eq]
  apply sum_mem
  intro i _
  by_cases hi : i ∈ J
  · simp [hx _ hi]
  · exact (puncture (F:=F) C J).smul_mem _ (subset_span ⟨i,by simpa using hi,rfl⟩)

theorem exact_frontier (f : I → F → F) (hf : ∀ i, ∃ u v, f i u ≠ f i v)
    (C : I → V) (r s : ℕ) :
    Guaranteed f C r s ↔ ∀ J : Finset I, J.card ≤ r → s ≤ Module.finrank F (puncture (F:=F) C J) := by
  refine ⟨?_,lower_frontier f hf C⟩
  intro h J hJ
  obtain ⟨x,w,D,hd,hout⟩ := h (selectors J) (by simpa [selectors] using hJ) 0 0
      (-(yLinear f C 0 0)) (fun _ => 0)
  have hmem (u : V) (hu : u ∈ D) : w+u ∈ puncture (F:=F) C J := by
    obtain ⟨y,hxy,heq⟩ := hout u hu
    rw [←heq]
    exact erased_mem f C J (selectors_zero J hxy)
  have hw : w ∈ puncture (F:=F) C J := by simpa using hmem 0 D.zero_mem
  have hD : D ≤ puncture (F:=F) C J := by
    intro u hu
    simpa using (puncture (F:=F) C J).sub_mem (hmem u hu) hw
  exact hd.trans (Submodule.finrank_mono hD)

#print axioms exact_frontier
end C04Geometry
