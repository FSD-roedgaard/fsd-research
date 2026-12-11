import Optimum
noncomputable section
open BigOperators
namespace C03Field
variable {F Ω Γ : Type} [Field F]

theorem table_pull {s S k f} (run : @Tables F Ω _ s S k f) (P : Γ → Ω)
    (S' : Submodule F (Γ → F)) (hS : ∀ w ∈ S, (fun x => w (P x)) ∈ S') :
    Tables s S' k (fun x => f (P x)) := by
  induction run generalizing S' with
  | free h => exact Tables.free (hS _ h)
  | @gate S k f U G hU _ ih =>
    apply Tables.gate (fun i x => U i (P x)) G (fun i => hS _ (hU i))
    apply ih
    rintro g ⟨w,hw,b,rfl⟩
    exact ⟨fun x => w (P x),hS w hw,b,rfl⟩

theorem table_add_free {s S k f} (run : @Tables F Ω _ s S k f) {a} (ha : a∈S) :
    Tables s S k (f+a) := by
  induction run with
  | free h => exact Tables.free (Submodule.add_mem _ h ha)
  | gate U G hU _ ih => exact Tables.gate U G hU (ih (old_mem _ _ ha))

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

def leftAt (D : Bil F X Y) (v : Y) : X →ₗ[F] F where
  toFun := fun x => D x v
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem start_shift (W : Submodule F (Bil F X Y)) (t : X × Y) (w) (hw : w ∈ start W) :
    (fun x => w (x+t)) ∈ start W := by
  obtain ⟨D,hD,a,b,c,rfl⟩ := hw
  refine ⟨D,hD,a + leftAt D t.2,b + D t.1,c+a t.1+b t.2+D t.1 t.2,?_⟩
  ext x; simp [mixed,leftAt]; ring

def corrected (M : Bil F X Y) (f : X × Y → F) (t x : X × Y) : F :=
    f (x+t) + (ev M x - ev M (x+t))

theorem shifted_table {W : Submodule F (Bil F X Y)} (M : Bil F X Y)
    {s k f} (run : Tables s (start W) k f) (t : X × Y) :
    Tables s (start W) k (corrected M f t) := by
  have h := table_pull run (fun x => x+t) (start W) (start_shift W t)
  apply table_add_free h (a:=fun x => ev M x-ev M (x+t))
  refine ⟨0,W.zero_mem, -(leftAt M t.2), -(M t.1), -(M t.1 t.2),?_⟩
  ext x; simp [ev,mixed,leftAt]; ring

variable [Fintype X] [Fintype Y]

omit [Field F] in
theorem hits_sum [DecidableEq F] {Ω : Type} [Fintype Ω] (f g : Ω → F) :
    hits f g = ∑ x, if f x=g x then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]; simp [hits]; congr 1; ext x; simp

theorem shifted_hits (M : Bil F X Y) (f : X × Y → F) (x : X × Y) :
    hits (fun t => corrected M f t x) (fun _ => ev M x) = hits f (ev M) := by
  classical
  simp only [hits_sum]
  have he (t) : corrected M f t x=ev M x ↔ f (x+t)=ev M (x+t) := by
    unfold corrected
    constructor <;> intro h <;> linear_combination h
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addLeft x) (fun z => if f z=ev M z then (1:ℕ) else 0)

variable [Fintype F] [FiniteDimensional F X]
/-- A uniformly randomized coin word t in X × Y gives the same exact optimal
    agreement fraction at every individual raw input. Each coin branch is an
    actual circuit with the same gate count. -/
theorem randomized_pointwise (W : Submodule F (Bil F X Y)) (M : Bil F X Y) (s k : ℕ) :
    let r := distance W M-s*k
    ∃ dec : (X × Y) → (X × Y) → F,
      (∀ t, Tables s (start W) k (dec t)) ∧
      ∀ x, hits (fun t => dec t x) (fun _ => ev M x)*Fintype.card F*Fintype.card F^r =
        (Fintype.card X*Fintype.card Y)*(Fintype.card F^r+(Fintype.card F-1)) := by
  obtain ⟨f,hf,he,_⟩ := optimal_profile W M s k
  refine ⟨corrected M f,shifted_table M hf,fun x => ?_⟩
  rwa [shifted_hits]

omit [Field F] [Fintype F] in
theorem seed_converse {Z T : Type} [Fintype Z] [Nonempty Z] [Fintype T]
    (target : Z → F) (dec : T → Z → F) (H : ℕ) (valid : ∀ t, hits (dec t) target ≤ H) :
    ∃ x, hits (fun t => dec t x) (fun _ => target x)*Fintype.card Z ≤ H*Fintype.card T := by
  classical
  by_contra! bad
  have hlt := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun x _ => bad x)
  have swap : (∑ x, hits (fun t => dec t x) (fun _ => target x))=∑ t, hits (dec t) target := by
    simp only [hits_sum]; rw [Finset.sum_comm]
  simp only [← Finset.sum_mul] at hlt
  rw [swap] at hlt
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => valid t)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at le hlt
  nlinarith only [hlt,Nat.mul_le_mul_right (Fintype.card Z) le]

theorem randomized_converse (W : Submodule F (Bil F X Y)) (M : Bil F X Y) (s k : ℕ)
    {T : Type} [Fintype T] (dec : T → X × Y → F)
    (valid : ∀ t, ∃ j≤k, Tables s (start W) j (dec t)) :
    let r := distance W M-s*k
    ∃ x, hits (fun t => dec t x) (fun _ => ev M x)*Fintype.card F*Fintype.card F^r ≤
       Fintype.card T*(Fintype.card F^r+(Fintype.card F-1)) := by
  obtain ⟨f,_,he,hm⟩ := optimal_profile W M s k
  obtain ⟨x,hx⟩ := seed_converse (ev M) dec (hits f (ev M)) (fun t => by
    obtain ⟨j,hj,rn⟩ := valid t; exact hm j hj _ rn)
  let N := Fintype.card X*Fintype.card Y
  let q := Fintype.card F
  let r := distance W M-s*k
  let a := hits (fun t => dec t x) (fun _ => ev M x)
  let h := hits f (ev M)
  rw [Fintype.card_prod] at hx
  change a*N ≤ h*Fintype.card T at hx
  change h*q*q^r = N*(q^r+(q-1)) at he
  refine ⟨x,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos : 0<N)
  change a*q*q^r*N ≤ (Fintype.card T*(q^r+(q-1)))*N
  calc
    _ = (a*N)*(q*q^r) := by ring
    _ ≤ (h*Fintype.card T)*(q*q^r) := Nat.mul_le_mul_right _ hx
    _ = (h*q*q^r)*Fintype.card T := by ring
    _ = _ := by rw [he]; ring

#print axioms randomized_converse
#print axioms randomized_pointwise
end C03Field
