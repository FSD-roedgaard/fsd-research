import Spectral

noncomputable section
namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {F I V : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module F V]

def Domain (eqs : List (Eqn I F)) (a b : Raw I F) : Set (Raw I F × Raw I F) :=
  {z | holds eqs a b z.1 z.2}

noncomputable instance instDomainFintype (eqs : List (Eqn I F)) (a b : Raw I F) :
    Fintype (Domain eqs a b) := Fintype.ofFinite _

def displacement (eqs : List (Eqn I F)) (a b u v : Raw I F)
    (zero : ∀ e ∈ eqs, e.1 u+e.2 v=0) : Domain eqs a b ≃ Domain eqs a b where
  toFun z := ⟨(z.val.1+u,z.val.2+v),by
    intro e he
    have H := z.property e he
    have he' := zero e he
    simp only [map_add]
    linear_combination H+he'⟩
  invFun z := ⟨(z.val.1-u,z.val.2-v),by
    intro e he
    have H := z.property e he
    have he' := zero e he
    simp only [map_sub]
    linear_combination H-he'⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp

theorem raw_flat_spectral (eqs : List (Eqn I F)) :
    ∃ J : Finset I, J.card ≤ eqs.length ∧ ∀ (a b : Raw I F)
      (ψ : AddChar F ℂ), ψ.IsPrimitive → ∀ (l : V →ₗ[F] F) (f : I → F → F)
      (C : I → V) (E : Raw I F →ₗ[F] V) (g : Raw I F → V) (cap : I → ℕ),
      (∀ i t, Nat.card {v : F // f i v=t} ≤ cap i) →
      ‖∑ z : Domain eqs a b, ψ (l (output f C E g z.val.1 z.val.2))‖ * Fintype.card (Raw I F)
       ≤ Fintype.card (Domain eqs a b) * (capProduct l C J cap:ℝ) := by
  classical
  obtain ⟨c,hJ,hc⟩ := raw_flat_chart eqs
  refine ⟨c.deleted,hJ,?_⟩
  intro a b ψ hp l f C E g cap hcap
  let T (x y : Raw I F) := displacement eqs a b (c.X x) (c.Y x+c.D y)
        (fun e he => hc e he x y)
  let φ (z : Domain eqs a b) := ψ (l (output f C E g z.val.1 z.val.2))
  let n := Fintype.card (Raw I F)
  have hz (z : Domain eqs a b) :
      ‖∑ x : Raw I F, ∑ y : Raw I F, φ (T x y z)‖ ≤ (capProduct l C c.deleted cap:ℝ)*n := by
    simpa [φ,T,displacement,add_assoc,n] using chart_spectrum ψ hp l f C E g c z.val.1 z.val.2 cap hcap
  have perm (x y : Raw I F) : ∑ z, φ (T x y z) = ∑ z, φ z := (T x y).sum_comp φ
  have same : (∑ z : Domain eqs a b, ∑ x : Raw I F, ∑ y : Raw I F, φ (T x y z)) =
      (n:ℂ)*((n:ℂ)* ∑ z, φ z) := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ x, (∑ z, ∑ y, φ (T x y z)) = ∑ y, ∑ z, φ (T x y z) from
      fun _ => Finset.sum_comm,perm]
    simp [n,nsmul_eq_mul]
  have H := (norm_sum_le (Finset.univ : Finset (Domain eqs a b)) _).trans (Finset.sum_le_sum (fun z _ => hz z))
  rw [same] at H
  simp only [norm_mul,Complex.norm_natCast,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ] at H
  have hpos : (0:ℝ)<n := by exact_mod_cast Fintype.card_pos
  change ‖∑ z, φ z‖ * n ≤ _
  apply (le_of_mul_le_mul_right ?_ hpos)
  calc
    (‖∑ z, φ z‖ * n) * n = (n:ℝ) * (n * ‖∑ z, φ z‖) := by ring
    _ ≤ _ := H
    _ = _ := by ring

#print axioms raw_flat_spectral
end C04Geometry
