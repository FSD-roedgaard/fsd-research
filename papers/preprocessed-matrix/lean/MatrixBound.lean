import Bent

/-! Shared matrix actions with arbitrary offline preprocessing. -/
namespace C07Matrix
open C07Elim Finset
open scoped Classical

variable {X ι O B : Type}

def Distinct (F : O → Wire (X × Wire ι)) : Prop :=
  ∀ x z, (∀ i y, F i (x,y) = F i (z,y)) → x = z

def Essential (F : O → Wire (X × Wire ι)) : Prop :=
  ∀ s t, (∀ i, ∃ b : Bool, ∀ x, (F i (x,s) ^^ F i (x,t)) = b) → s = t

/-- These are exactly the two invariance properties needed below.
    The direct affine parts of each charged operand have both. -/
private structure Stable (E : X × Wire ι → B) : Prop where
  shift : ∀ x z s t, E (x,s) = E (z,t) →
    ∀ y, E (x,bx s y) = E (z,bx t y)
  move : ∀ x s t, E (x,s) = E (x,t) →
    ∀ z, E (z,s) = E (z,t)

/-- A wire has an arbitrary offline part, a linear query part and a
    readout depending only on the common signature. -/
private def Factored (E : X × Wire ι → B) (f : Wire (X × Wire ι)) : Prop :=
  ∃ (u : Wire X) (l : Wire (Wire ι)) (g : Wire B), Lin l ∧
    ∀ x y, f (x,y) = ((u x ^^ l y) ^^ g (E (x,y)))

private theorem inject {E : X × Wire ι → B} {F : O → Wire (X × Wire ι)}
    (linear : ∀ i x, Lin (fun y => F i (x,y)))
    (dist : Distinct F) (essential : Essential F) (stable : Stable E)
    (ans : ∀ i, Factored E (F i)) : Function.Injective E := by
  rintro ⟨x,s⟩ ⟨z,t⟩ eq
  have ex : x=z := by
    apply dist
    intro i y
    obtain ⟨u,l,g,hl,hg⟩ := ans i
    have diff (a : X) (b : Wire ι) : F i (a,y) =
        ((l y ^^ g (E (a,bx b y))) ^^ g (E (a,b))) := by
      have ef : F i (a,bx b y) = (F i (a,b) ^^ F i (a,y)) := (linear i a).xor b y
      have first : F i (a,y) = (F i (a,bx b y) ^^ F i (a,b)) := by
        rw [ef]
        cases F i (a,b) <;> cases F i (a,y) <;> rfl
      rw [first,hg,hg,hl.xor,←Bool.xor_assoc (u a) (l b)]
      rw [Bool.xor_assoc (u a ^^ l b) (l y),exchange,Bool.xor_self,Bool.false_xor]
    rw [diff x s,diff z t,stable.shift x z s t eq y,eq]
  subst z
  have es : s=t := by
    apply essential
    intro i
    obtain ⟨u,l,g,hl,hg⟩ := ans i
    refine ⟨l s ^^ l t,?_⟩
    intro a
    rw [hg,hg,stable.move x s t eq a,exchange,Bool.xor_self,Bool.xor_false,exchange,
      Bool.xor_self,Bool.false_xor]
  rw [es]

private theorem bound_aux [Fintype X] [Fintype ι]
    {F : O → Wire (X × Wire ι)} {U T k}
    (linear : ∀ i x, Lin (fun y => F i (x,y)))
    (dist : Distinct F) (essential : Essential F)
    (r : Run U k T) (out : ∀ i, T (F i)) :
    ∀ (B : Type) [Fintype B] (E : X × Wire ι → B), Stable E →
      (∀ f, U f → Factored E f) →
      Fintype.card X * 2^(Fintype.card ι) ≤ Fintype.card B * 4^k := by
  induction r with
  | nil =>
    intro B _ E stable fact
    have h := Fintype.card_le_of_injective E
      (inject linear dist essential stable (fun i => fact _ (out i)))
    simpa [Wire,Fintype.card_pi] using h
  | @next U T k a b ha hb _ ih =>
    intro B _ E stable fact
    obtain ⟨p,l,g,hl,ea⟩ := fact a ha
    obtain ⟨q,m,h,hm,eb⟩ := fact b hb
    let D (z : X × Wire ι) : Bool × Bool × B :=
      (p z.1 ^^ l z.2,q z.1 ^^ m z.2,E z)
    have valid : Stable D := by
      constructor
      · intro x z s t eq y
        simp only [D,Prod.mk.injEq] at eq
        simp only [D,hl.xor,hm.xor,←Bool.xor_assoc,eq.1,eq.2.1,stable.shift _ _ _ _ eq.2.2 y]
      · intro x s t eq z
        simp only [D,Prod.mk.injEq,Bool.xor_right_inj] at eq
        simp only [D,eq.1,eq.2.1,stable.move _ _ _ eq.2.2 z]
    let v (w : Bool × Bool × B) := (w.1 ^^ g w.2.2) && (w.2.1 ^^ h w.2.2)
    have ev (x y) : ba a b (x,y) = v (D (x,y)) := by simp only [ba,ea,eb]; rfl
    have next : ∀ f, adjoin U (ba a b) f → Factored D f := by
      rintro f (hf|⟨w,hw,rfl⟩)
      · obtain ⟨u,j,t,hj,ew⟩ := fact f hf
        exact ⟨u,j,fun d => t d.2.2,hj,ew⟩
      · obtain ⟨u,j,t,hj,ew⟩ := fact w hw
        refine ⟨u,j,fun d => t d.2.2 ^^ v d,hj,?_⟩
        intro x y
        change (w (x,y) ^^ ba a b (x,y)) = _
        rw [ew,ev,Bool.xor_assoc]
    have h := ih out _ D valid next
    simpa [Fintype.card_prod,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

/-- k binary AND gates, unrestricted affine gates, and any preprocessing
    selected from V. The topology and linear forms are fixed. -/
theorem shared_bound [Fintype X] [Fintype ι]
    {F : O → Wire (X × Wire ι)} {V : Wire X → Prop} {T k}
    (linear : ∀ i x, Lin (fun y => F i (x,y)))
    (dist : Distinct F) (essential : Essential F)
    (r : Run (Lift V) k T) (out : ∀ i, T (F i)) :
    Fintype.card X * 2^(Fintype.card ι) ≤ 4^k := by
  have stable : Stable (fun _ : X × Wire ι => ()) :=
    ⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  have init : ∀ f, Lift V f → Factored (fun _ : X × Wire ι => ()) f := by
    rintro f ⟨u,l,_,hl,ef⟩
    exact ⟨u,l,zero,hl,by intro x y; simp [zero,ef]⟩
  simpa using bound_aux linear dist essential r out Unit _ stable init

abbrev Record (m n : ℕ) := Fin m → Wire (Fin n)

noncomputable def action {m n : ℕ} (i : Fin m) :
    Wire (Record m n × Wire (Fin n)) := fun p => dot (p.1 i) p.2

theorem action_distinct (m n : ℕ) : Distinct (action (m:=m) (n:=n)) := by
  intro A B e
  funext i j
  have h := e i (unitAt j)
  simp only [action] at h
  rwa [dot_comm,dot_unit,dot_comm,dot_unit] at h

theorem action_essential {m n : ℕ} (hm : 0 < m) :
    Essential (action (m:=m) (n:=n)) := by
  intro s t h
  obtain ⟨b,e⟩ := h ⟨0,hm⟩
  have ez := e (fun _ => zero)
  simp only [action,dot_zero,Bool.xor_self] at ez
  funext j
  have eu := e (fun _ => unitAt j)
  simp only [action,dot_unit,← ez] at eu
  cases a : s j <;> cases b : t j <;> simp [a,b] at eu ⊢

/-- The shared matrix-vector product, with every arbitrary Boolean
    function of the matrix available free before the online run. -/
theorem matrix_bound {m n : ℕ} (hm : 0 < m)
    {V : Wire (Record m n) → Prop} {T k}
    (r : Run (Lift V) k T) (out : ∀ i, T (action i)) :
    m*n+n ≤ 2*k := by
  have h := shared_bound (fun i A => dot_linear (A i)) (action_distinct m n)
    (action_essential hm) r out
  have c : Fintype.card (Record m n) = 2 ^ (m*n) := by
    simp [Record,Wire,Fintype.card_pi,Nat.pow_mul,Nat.mul_comm m n]
  rw [c,Fintype.card_fin,← pow_add,show 4 = 2^2 by rfl,← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

#print axioms shared_bound
#print axioms matrix_bound
end C07Matrix
