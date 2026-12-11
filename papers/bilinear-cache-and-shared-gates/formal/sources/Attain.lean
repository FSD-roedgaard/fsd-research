import Peak

noncomputable section
namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {F I T : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
variable [Fintype T] [DecidableEq T]

def remain {V : Type*} [AddCommGroup V] [Module F V] (f : I → F → F) (C : I → V)
    (J : Finset I) (mode x : Raw I F) : Raw I F →ₗ[F] V :=
  combine (fun i => (if i ∈ J then 0 else f i (x i)-mode i) • C i)

def counts (f : I → F → F) (mode : Raw I F) (i : I) :=
  Nat.card { t : F // f i t=mode i }

theorem remain_zero {V : Type*} [AddCommGroup V] [Module F V] (l : V →ₗ[F] F)
    (f : I → F → F) (C : I → V) (J : Finset I) (mode x : Raw I F) :
    l.comp (remain f C J mode x)=0 ↔ ∀ i ∉ J, l (C i)≠0 → f i (x i)=mode i := by
  classical
  constructor
  · intro h i hi hci
    have col (v : I → V) : combine (F:=F) v (unit i) = v i := by
      rw [combine_apply]
      simp [unit,Pi.single_apply,ite_smul]
    have H := DFunLike.congr_fun h (unit i)
    change l (combine _ (unit i)) = 0 at H
    rw [col] at H
    simpa [hi,hci,sub_eq_zero] using H
  · intro h
    apply LinearMap.ext
    intro y
    change l (remain f C J mode x y) = 0
    rw [remain,combine_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ J
    · simp [hi]
    by_cases hc : l (C i)=0
    · simp [hi,hc]
    · simp [hi,h i hi hc]

theorem remain_spectrum {V : Type*} [AddCommGroup V] [Module F V] (l : V →ₗ[F] F)
    (f : I → F → F) (C : I → V) (J : Finset I) (mode : Raw I F)
    (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) :
    (∑ x : Raw I F, ∑ y : Raw I F, ψ (l (remain f C J mode x y))) =
      (capProduct l C J (counts f mode):ℂ) * Fintype.card (Raw I F) := by
  classical
  let good (x : Raw I F) := l.comp (remain f C J mode x)=0
  have hz (x : Raw I F) : (∑ y : Raw I F, ψ (l (remain f C J mode x y))) =
      if good x then (Fintype.card (Raw I F):ℂ) else 0 :=
    orth ψ hp (l.comp (remain f C J mode x))
  let cols (i : I) := if i ∉ J ∧ l (C i) ≠ 0 then Finset.univ.filter
      (fun v : F => f i v=mode i) else Finset.univ
  have heq : Finset.univ.filter good = Fintype.piFinset cols := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    rw [show good x ↔ _ from remain_zero l f C J mode x]
    constructor
    · intro h i
      by_cases hi : i ∉ J ∧ l (C i) ≠ 0
      · simp [cols,hi,h i hi.1 hi.2]
      · simp [cols,hi]
    · intro h i hi hci
      simpa [cols,hi,hci] using h i
  have hnum : (Finset.univ.filter good).card = capProduct l C J (counts f mode) := by
    rw [heq,Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∉ J ∧ l (C i) ≠ 0
    · simp [cols,h,counts,Nat.card_eq_fintype_card,Fintype.card_subtype]
    · simp [cols,h]
  simp_rw [hz]
  rw [← Finset.sum_filter]
  simp [hnum,nsmul_eq_mul]

theorem remain_hits (f : I → F → F) (C : I → T→F) (J : Finset I) (mode : Raw I F) :
    hits (fun z : Raw I F × Raw I F => remain f C J mode z.1 z.2) * Fintype.card (T→F) =
      Fintype.card (Raw I F) * ∑ v : T→F, capProduct (dotL v) C J (counts f mode) := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hp := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have h := fourier_sum (fun z : Raw I F × Raw I F => remain f C J mode z.1 z.2) ψ hp
  simp_rw [Fintype.sum_prod_type,remain_spectrum _ f C J mode ψ hp] at h
  rw [← Finset.sum_mul,mul_comm _ (Fintype.card (Raw I F):ℂ)] at h
  exact_mod_cast h.symm

#print axioms remain_spectrum
#print axioms remain_hits
end C04Geometry
