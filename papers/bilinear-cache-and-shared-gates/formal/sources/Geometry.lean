import FlatChart
import Mathlib.Tactic.LinearCombination

namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {F I V : Type*} [Field F] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module F V]

private theorem on_congr {v w : I → V} {S : Set I}
    (h : ∀ i ∈ S, v i = w i) (hl : LinearIndepOn F v S) : LinearIndepOn F w S := by
  have eq : (fun i : S => w i) = fun i : S => v i := funext fun i => (h i i.2).symm
  change LinearIndependent F (fun i : S => w i)
  rwa [eq]

theorem slope_choices (S : Finset I) (C U : I → V) (f : I → F → F)
    (hc : LinearIndepOn F C (S : Set I)) (hf : ∀ i ∈ S, ∃ a b, f i a ≠ f i b) :
    ∃ z : Raw I F, LinearIndepOn F (fun i => f i (z i) • C i + U i) (S : Set I) := by
  classical
  have partial_choice (T : Finset I) (hT : T ⊆ S) :
      ∃ z : Raw I F, LinearIndepOn F
        (fun i => if i ∈ T then f i (z i) • C i + U i else C i) (S : Set I) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simpa using hc⟩
    | @insert i T hi ih =>
      have his := hT (Finset.mem_insert_self i T)
      obtain ⟨z,hz⟩ := ih (fun j hj => hT (Finset.mem_insert_of_mem hj))
      let v : I → V := fun j => if j ∈ T then f j (z j) • C j + U j else C j
      let R : Set I := (S : Set I) \ {i}
      have hR : i ∉ R := by simp [R]
      have heq : insert i R = (S : Set I) := Set.insert_diff_self_of_mem his
      have hz' : LinearIndepOn F v (insert i R) := by simpa [heq] using hz
      obtain ⟨hvi,hout⟩ := (linearIndepOn_insert hR).mp hz'
      let K := Submodule.span F (v '' R)
      have hC : C i ∉ K := by simpa [v,hi,K] using hout
      have good : ∃ t, f i t • C i + U i ∉ K := by
        by_contra! h
        obtain ⟨a,b,hab⟩ := hf i his
        have hd := K.sub_mem (h a) (h b)
        have hd' : (f i a - f i b) • C i ∈ K := by
          rwa [sub_smul, ← add_sub_add_right_eq_sub _ _ (U i)]
        have hn := K.smul_mem ((f i a - f i b)⁻¹) hd'
        exact hC (by simpa [smul_smul, sub_ne_zero.mpr hab] using hn)
      obtain ⟨t,ht⟩ := good
      let z' := Function.update z i t
      let w : I → V := fun j => if j ∈ insert i T then f j (z' j) • C j + U j else C j
      have agree : ∀ j ∈ R, v j = w j := by
        intro j hj
        have hji : j ≠ i := fun h => hR (h ▸ hj)
        simp [v,w,z',hji]
      refine ⟨z', ?_⟩
      change LinearIndepOn F w (S : Set I)
      rw [← heq,linearIndepOn_insert hR]
      refine ⟨on_congr agree hvi,?_⟩
      rw [← Set.image_congr agree]
      simpa [K,w,z'] using ht
  obtain ⟨z,h⟩ := partial_choice S (fun _ hu => hu)
  exact ⟨z,on_congr (fun i hi => by change i ∈ S at hi; simp [hi]) h⟩

def yLinear (f : I → F → F) (C : I → V) (E : Raw I F →ₗ[F] V) (x : Raw I F) :
    Raw I F →ₗ[F] V :=
  E + ∑ i, (LinearMap.proj i : Row I F).smulRight (f i (x i) • C i)

def output (f : I → F → F) (C : I → V) (E : Raw I F →ₗ[F] V)
    (g : Raw I F → V) (x y : Raw I F) : V :=
  g x + yLinear f C E x y

theorem y_variation (f : I → F → F) (C : I → V) (E : Raw I F →ₗ[F] V)
    (c : Chart I F) (a x : Raw I F) {j : I} (hj : j ∉ c.deleted) :
    yLinear f C E (a+c.X x) (c.D (unit j)) - yLinear f C E a (c.D (unit j))
      = (f j (a j + x j) - f j (a j)) • C j := by
  classical
  let d := c.D (unit j)
  have term (i : I) :
      (d i) • (f i ((a+c.X x) i) • C i) - (d i) • (f i (a i) • C i) =
      if i = j then (f j (a j + x j) - f j (a j)) • C j else 0 := by
    by_cases hi : i ∈ c.deleted
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      rcases c.fixed i hi with h | h
      · simp [Pi.add_apply, h, hne]
      · simp [d,h,hne]
    · have hd : d i = unit (F := F) j i := (c.free i hi _).2.2
      by_cases he : i=j
      · subst i
        simp [hd,unit,(c.free j hj x).1,sub_smul]
      · simp [hd,unit,Pi.single_eq_of_ne he,he]
  change yLinear f C E _ d - yLinear f C E _ d = _
  simp only [yLinear, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [term]
  simp

def holds (eqs : List (Eqn I F)) (a b x y : Raw I F) : Prop :=
  ∀ e ∈ eqs, e.1 x + e.2 y = e.1 a + e.2 b

theorem chart_lies (eqs : List (Eqn I F)) (c : Chart I F) (hc : ∀ e ∈ eqs, c.solves e)
    (a b x y : Raw I F) : holds eqs a b (a+c.X x) (b+c.Y x + c.D y) := by
  intro e he
  have h := hc e he x y
  simp only [map_add] at h ⊢
  linear_combination h

noncomputable def combine {K : Type*} [Fintype K] (v : K → V) : (K → F) →ₗ[F] V :=
  ∑ i, (LinearMap.proj i : Row K F).smulRight (v i)

theorem combine_apply {K : Type*} [Fintype K] (v : K → V) (u : K → F) :
    combine v u = ∑ i, u i • v i := by simp [combine]

theorem combine_injective {K : Type*} [Fintype K] (v : K → V) (hv : LinearIndependent F v) :
    Function.Injective (combine (F:=F) v) := by
  intro x y he
  have eq : combine v (x-y) = (0:V) := by rw [map_sub,he,sub_self]
  rw [combine_apply] at eq
  have h := Fintype.linearIndependent_iff.mp hv _ eq
  exact funext fun i => sub_eq_zero.mp (h i)

theorem affine_flat_survival (eqs : List (Eqn I F)) (a b : Raw I F)
    (f : I → F → F) (hf : ∀ i, ∃ u v, f i u ≠ f i v) (C : I → V)
    (E : Raw I F →ₗ[F] V) (g : Raw I F → V) :
    ∃ J : Finset I, J.card ≤ eqs.length ∧
      ∀ S : Finset I, Disjoint S J → LinearIndepOn F C (S : Set I) →
      ∃ x : Raw I F, ∃ w : V, ∃ L : (S → F) →ₗ[F] V, Function.Injective L ∧
        ∀ t, ∃ y, holds eqs a b x y ∧ output f C E g x y = w+L t := by
  classical
  obtain ⟨c,hcard,hsol⟩ := raw_flat_chart eqs
  refine ⟨c.deleted,hcard,?_⟩
  intro S hS hs
  let U (j : I) := yLinear f C E a (c.D (unit j)) - f j (a j) • C j
  obtain ⟨z,hz⟩ := slope_choices S C U (fun i s => f i (a i+s)) hs (by
    intro i _
    obtain ⟨u,v,h⟩ := hf i
    exact ⟨u-a i, v-a i, by simpa using h⟩)
  let x := a+c.X z
  let y₀ := b+c.Y z
  let v (j : S) := yLinear f C E x (c.D (unit j.val))
  have hind : LinearIndependent F v := by
    change LinearIndepOn F (fun j => yLinear f C E x (c.D (unit j))) (S : Set I)
    apply on_congr _ hz
    intro j hj
    have hv := y_variation f C E c a z (j:=j) (Finset.disjoint_left.mp hS hj)
    simp only [sub_smul] at hv
    dsimp [U,x]
    calc
      _ = (f j (a j + z j) • C j - f j (a j) • C j) + yLinear f C E a (c.D (unit j)) := by abel
      _ = _ := by rw [← hv, sub_add_cancel]
  refine ⟨x,output f C E g x y₀,combine v,combine_injective _ hind,?_⟩
  intro t
  let inc : Raw I F := ∑ j : S, t j • unit j.val
  refine ⟨y₀+c.D inc,chart_lies eqs c hsol a b z inc,?_⟩
  simp [output, inc, combine_apply, v, add_assoc]

#print axioms affine_flat_survival
end C04Geometry
