import Weights
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {F I V : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module F V]

theorem orth {W : Type*} [AddCommGroup W] [Module F W] [Fintype W]
    (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (l : W →ₗ[F] F) [Decidable (l=0)] :
    ∑ y, ψ (l y) = if l=0 then (Fintype.card W:ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · have hn : ∃ u, l u ≠ 0 := by
      by_contra! hc
      exact h (LinearMap.ext fun y => hc y)
    obtain ⟨u,hu⟩ := hn
    obtain ⟨s,hs⟩ := AddChar.ne_one_iff.mp (hp (one_ne_zero : (1:F)≠0))
    have hψ : ψ s ≠ 1 := by simpa [AddChar.mulShift_apply] using hs
    apply AddChar.sum_eq_zero_of_ne_one (ψ := ψ.compAddMonoidHom l.toAddMonoidHom)
    apply AddChar.ne_one_iff.mpr
    exact ⟨(s/l u) • u,by simpa [div_mul_cancel₀ _ hu] using hψ⟩

def testslope (l : V →ₗ[F] F) (f : I → F → F) (C : I → V) (E : Raw I F →ₗ[F] V)
    (c : Chart I F) (a x : Raw I F) : Row I F :=
  l.comp ((yLinear f C E (a+c.X x)).comp c.D)

def capProduct (l : V →ₗ[F] F) (C : I → V) (J : Finset I) (cap : I → ℕ) : ℕ := by
  classical
  exact ∏ i, if i ∉ J ∧ l (C i) ≠ 0 then cap i else Fintype.card F

theorem good_count (l : V →ₗ[F] F) (f : I → F → F) (C : I → V)
    (E : Raw I F →ₗ[F] V) (c : Chart I F) (a : Raw I F) (cap : I → ℕ)
    (hcap : ∀ i t, Nat.card {v : F // f i v=t} ≤ cap i) [DecidablePred (fun x => testslope l f C E c a x=0)] :
    (Finset.univ.filter (fun x => testslope l f C E c a x=0)).card ≤ capProduct l C c.deleted cap := by
  classical
  let good := Finset.univ.filter (fun x => testslope l f C E c a x=0)
  by_cases hex : good.Nonempty
  · obtain ⟨z,hz⟩ := hex
    let constrained (i : I) := i ∉ c.deleted ∧ l (C i) ≠ 0
    let choices (i : I) : Finset F := if constrained i then
      Finset.univ.filter (fun t => f i t = f i (a i+z i)) else Finset.univ
    have coinc (x : Raw I F) (hx : x ∈ good) {i : I} (hi : constrained i) :
        f i (a i+x i) = f i (a i+z i) := by
      have hx' := (Finset.mem_filter.mp hx).2
      have hz' := (Finset.mem_filter.mp hz).2
      have var (w : Raw I F) (hw : testslope l f C E c a w=0) := congrArg l
        (y_variation f C E c a w hi.1)
      have A := var x hx'
      have B := var z hz'
      have zero (w : Raw I F) (hw : testslope l f C E c a w=0) :
          l (yLinear f C E (a+c.X w) (c.D (unit i))) = 0 :=
        DFunLike.congr_fun hw (unit i)
      simp only [map_sub,map_smul,smul_eq_mul,zero _ hx',zero _ hz'] at A B
      exact sub_left_inj.mp (mul_right_cancel₀ hi.2 (A.symm.trans B))
    let inj (x : good) : Fintype.piFinset choices := ⟨a+x.val, by
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : constrained i
      · simpa [choices,hi] using coinc x x.2 hi
      · simp [choices,hi]⟩
    have H := Fintype.card_le_of_injective inj (show Function.Injective inj from
      fun x y h => Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
    change good.card ≤ _
    have bound : ∀ i, (choices i).card ≤ if constrained i then cap i else Fintype.card F := by
      intro i
      by_cases hi : constrained i
      · simpa [choices,hi,Nat.card_eq_fintype_card,Fintype.card_subtype] using hcap i (f i (a i+z i))
      · simp [choices,hi]
    exact (by simpa only [Fintype.card_coe,Fintype.card_piFinset] using H : good.card ≤ ∏ i, (choices i).card).trans
        (Finset.prod_le_prod' (fun i _ => bound i))
  · have H := Finset.not_nonempty_iff_eq_empty.mp hex
    change good.card ≤ _
    simp [H]

theorem chart_spectrum (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (l : V →ₗ[F] F)
    (f : I → F → F) (C : I → V) (E : Raw I F →ₗ[F] V) (g : Raw I F → V)
    (c : Chart I F) (a b : Raw I F) (cap : I → ℕ)
    (hcap : ∀ i t, Nat.card {v : F // f i v=t} ≤ cap i) :
    ‖∑ x : Raw I F, ∑ y : Raw I F, ψ (l (output f C E g (a+c.X x) (b+c.Y x+c.D y)))‖
        ≤ (capProduct l C c.deleted cap:ℝ)*Fintype.card (Raw I F) := by
  classical
  let d (x : Raw I F) := testslope l f C E c a x
  let γ x := l (output f C E g (a+c.X x) (b+c.Y x))
  have factor (x y : Raw I F) : l (output f C E g (a+c.X x) (b+c.Y x+c.D y)) =
      γ x + d x y := by simp [γ,d,output,testslope,add_assoc]
  simp_rw [factor,ψ.map_add_eq_mul,← Finset.mul_sum,orth ψ hp]
  refine (norm_sum_le _ _).trans ?_
  have norm (x : Raw I F) : ‖ψ (γ x) * (if d x=0 then (Fintype.card (Raw I F):ℂ) else 0)‖ =
      if d x=0 then (Fintype.card (Raw I F):ℝ) else 0 := by
    split_ifs <;> simp [norm_mul,ψ.norm_apply]
  simp_rw [norm]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast good_count l f C E c a cap hcap) (by positivity)

#print axioms chart_spectrum
end C04Geometry
