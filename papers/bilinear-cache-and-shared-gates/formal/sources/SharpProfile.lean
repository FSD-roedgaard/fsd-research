import Packed
noncomputable section
open BigOperators
namespace C03Field
variable {F X Y : Type} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [FiniteDimensional F X]

/-- Split any finite-rank map into exact prescribed complementary ranks. -/
theorem split_rank (R : Bil F X Y) {h t : ℕ}
    (hd : Module.finrank F (LinearMap.range R) = h+t) :
    ∃ L H : Bil F X Y, L+H=R ∧
      Module.finrank F (LinearMap.range L)=h ∧ Module.finrank F (LinearMap.range H)=t := by
  classical
  let A := Fin h → F
  let B := Fin t → F
  letI : Module.Free F (LinearMap.range R) := by exact Module.Free.of_divisionRing F (LinearMap.range R)
  let e : LinearMap.range R ≃ₗ[F] (A × B) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [A,B,Module.finrank_prod] using hd)
  let p := e.toLinearMap.comp R.rangeRestrict
  let J := (LinearMap.range R).subtype.comp e.symm.toLinearMap
  let l := J.comp (LinearMap.inl F A B)
  let r := J.comp (LinearMap.inr F A B)
  let a := (LinearMap.fst F A B).comp p
  let b := (LinearMap.snd F A B).comp p
  have hp : Function.Surjective p := e.surjective.comp R.surjective_rangeRestrict
  have hj : Function.Injective J := Subtype.val_injective.comp e.symm.injective
  have ha : Function.Surjective a := (Prod.fst_surjective).comp hp
  have hb : Function.Surjective b := (Prod.snd_surjective).comp hp
  have hl : Function.Injective l := hj.comp (by intro x y he; exact congrArg Prod.fst he)
  have hr : Function.Injective r := hj.comp (by intro x y he; exact congrArg Prod.snd he)
  refine ⟨l.comp a,r.comp b,?_,?_,?_⟩
  · apply LinearMap.ext; intro x
    change J ((p x).1,0) + J (0,(p x).2) = R x
    rw [← map_add]
    have he : ((p x).1,(0:B)) + (0,(p x).2) = p x := by ext <;> simp
    rw [he]
    change ((e.symm (e (R.rangeRestrict x)) : LinearMap.range R) : Y →ₗ[F] F) = _
    rw [e.symm_apply_apply]; rfl
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr ha),LinearMap.finrank_range_of_inj hl]
    simp [A]
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hb),LinearMap.finrank_range_of_inj hr]
    simp [B]

variable [Fintype F] [Fintype X] [Fintype Y]

omit [FiniteDimensional F X] [Fintype F] in
theorem unshifted (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) (R : Bil F X Y) :
    mass ψ (fun _ => 0) (ev R) = (Nat.card (LinearMap.ker R) : ℂ) * Fintype.card Y := by
  classical
  simp only [mass,sub_zero,Fintype.sum_prod_type,ev]
  simp_rw [lin_orth ψ hp]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x => R x=0)).card = Nat.card (LinearMap.ker R) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x => R x=0)).symm
  rw [hc]

theorem zero_count (R : Bil F X Y) :
    hits (ev R) (fun _ => 0) * Fintype.card F * Fintype.card F^(Module.finrank F (LinearMap.range R)) =
      (Fintype.card X * Fintype.card Y) *
        (Fintype.card F^(Module.finrank F (LinearMap.range R))+(Fintype.card F-1)) := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let T := fun v => mass (ψ.mulShift v) (fun _ => 0) (ev R)
  have h0 : T 0 = ((Fintype.card X * Fintype.card Y : ℕ) : ℂ) := by simp [T,mass,AddChar.mulShift_apply]
  have hn (v : F) (hv : v≠0) : T v = (Nat.card (LinearMap.ker R):ℂ)*Fintype.card Y :=
    unshifted (ψ.mulShift v) (AddChar.IsPrimitive.of_ne_one (hp hv)) R
  let K := Nat.card (LinearMap.ker R)
  let N := Fintype.card X * Fintype.card Y
  let q := Fintype.card F
  let h := hits (ev R) (fun _ => 0)
  have he : (q:ℂ)*h = (N:ℂ) + ((q-1:ℕ):ℂ) * (K*Fintype.card Y) := by
    rw [← show ∑ v, T v = (q:ℂ)*h from all_freq ψ hp (fun _ => 0) (ev R),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (0:F)),h0]
    rw [Finset.sum_congr rfl (fun v hv => hn v (Finset.mem_erase.mp hv).1)]
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ (0:F)),Finset.card_univ,nsmul_eq_mul]
    exact add_comm .. 
  have en : q*h = N + (q-1)*(K*Fintype.card Y) := by exact_mod_cast he
  have ek : K*q^(Module.finrank F (LinearMap.range R))=Fintype.card X := by
    dsimp [K,q]
    rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_eq_fintype_card,← pow_add,add_comm,
      LinearMap.finrank_range_add_finrank_ker R,← Module.card_eq_pow_finrank]
  let P := q^(Module.finrank F (LinearMap.range R))
  change h * q * P = N * (P + (q-1))
  rw [mul_comm h q,en]
  change K * P = Fintype.card X at ek
  dsimp only [N]
  calc
    _ = (Fintype.card X * Fintype.card Y) * P + (K*P) * Fintype.card Y * (q-1) := by ring
    _ = _ := by rw [ek]; ring

/-- The optimal agreement numerator is attained by a real circuit. -/
theorem profile_attained_matrix (W : Submodule F (Bil F X Y)) (M D : Bil F X Y) (hD : D∈W)
    (s k : ℕ) : let d := Module.finrank F (LinearMap.range (M-D))
    let t := d-s*k
    ∃ B, Tables s (start W) k (ev B) ∧ hits (ev B) (ev M)*Fintype.card F*Fintype.card F^t =
      (Fintype.card X*Fintype.card Y)*(Fintype.card F^t+(Fintype.card F-1)) := by
  classical
  dsimp only
  let d := Module.finrank F (LinearMap.range (M-D))
  let t := d-s*k
  let h := min d (s*k)
  have ds : d=h+t := by dsimp only [h,t]; omega
  obtain ⟨L,H,he,hl,hr⟩ := split_rank (M-D) ds
  have hp : D+L-M = -H := by rw [show M = L+H+D by rw [he]; abel]; abel
  have hc : hits (ev (D+L)) (ev M) = hits (ev H) (fun _ => 0) := by
    unfold hits
    congr 1
    apply Finset.filter_congr; intro z _
    have hz := congrArg (fun B : Bil F X Y => B z.1 z.2) hp
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply] at hz
    simp only [ev,LinearMap.add_apply]; constructor
    · intro hh; rw [hh] at hz; simpa using hz
    · intro hh; rw [hh,neg_zero] at hz; exact sub_eq_zero.mp hz
  refine ⟨D+L,packed_rank_upper W (D+L) D hD (by rw [show D+L-D=L by abel,hl]; exact min_le_right ..),?_⟩
  rw [hc]
  have hz := zero_count H
  rw [hr] at hz
  exact hz

theorem profile_attained (W : Submodule F (Bil F X Y)) (M D : Bil F X Y) (hD : D∈W)
    (s k : ℕ) : let t := Module.finrank F (LinearMap.range (M-D))-s*k
    ∃ f, Tables s (start W) k f ∧ hits f (ev M)*Fintype.card F*Fintype.card F^t =
      (Fintype.card X*Fintype.card Y)*(Fintype.card F^t+(Fintype.card F-1)) := by
  obtain ⟨B,hr,he⟩ := profile_attained_matrix W M D hD s k
  exact ⟨ev B,hr,he⟩

#print axioms profile_attained
end C03Field
