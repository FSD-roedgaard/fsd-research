import Walsh
namespace C05Periods
open C01 C01Lift C04Fiber C04Signed C04Walsh

def Same {X : Type} (L : List (Wire X)) (x y : X) := ∀ u ∈ L, u x = u y

theorem same_enc {X : Type} (L : List (Wire X)) (x y : X) :
    Same L x y ↔ enc L x = enc L y := by
  induction L with
  | nil => simp [Same,enc]
  | cons a L ih =>
    change Same (a::L) x y ↔ ((a x,enc L x) : Bool × Cube L.length)=(a y,enc L y)
    rw [Prod.mk.injEq,←ih]
    simp [Same,List.mem_cons,forall_eq_or_imp]

theorem aff_delta {n} {a : Wire (Cube n)} (ha : Aff n a) (h x : Cube n) :
    (a x ^^ a (addMask n h x)) = (a (origin n) ^^ a h) := by
  induction n with
  | zero => cases h; cases x; rfl
  | succ n ih =>
    obtain ⟨b,g,hg,H⟩:=ha; obtain ⟨t,h⟩:=h; obtain ⟨s,x⟩:=x
    simp only [origin,addMask,H,Bool.and_false,Bool.false_xor]
    have E:=ih hg h x
    exact (by decide : ∀ b t s xx yy zz ww : Bool, (xx ^^ yy)=(zz ^^ ww) →
      (((b && s) ^^ xx) ^^ ((b && (t ^^ s)) ^^ yy))=(zz ^^ ((b && t) ^^ ww))) b t s _ _ _ _ E

theorem same_shift {n} {L : List (Wire (Cube n))} (hl : ∀ u∈L, Aff n u)
    (h x : Cube n) : Same L x (addMask n h x) ↔ Same L (origin n) h := by
  have eq (u) (hu : u∈L) := aff_delta (hl u hu) h x
  have base : ∀ a b c d : Bool, (a ^^ b)=(c ^^ d) → (a=b ↔ c=d) := by decide
  exact ⟨fun H u hu => (base _ _ _ _ (eq u hu)).mp (H u hu),
    fun H u hu => (base _ _ _ _ (eq u hu)).mpr (H u hu)⟩

def Inv {n} (C D : List (Wire (Cube n))) (S : Wire (Cube n) → Prop) :=
  ∀ f, S f → ∃ a, Aff n a ∧ ∀ x y, Same C x y → Same D x y →
    (f x ^^ f y) = (a x ^^ a y)

theorem extract_run {n k} (C D : List (Wire (Cube n))) {S T}
    (r : Run S k T) (inv : Inv C D S) (aff : ∀ u∈D, Aff n u) :
    ∃ E : List (Wire (Cube n)), E.length = D.length+2*k ∧
      (∀ u∈E, Aff n u) ∧ Inv C E T := by
  induction r generalizing D with
  | nil => exact ⟨D,by simp,aff,inv⟩
  | @next S T k u v hu hv _ ih =>
    obtain ⟨a,ha,wa⟩ := inv u hu
    obtain ⟨b,hb,wb⟩ := inv v hv
    let D' := a::b::D
    have hd : ∀ f∈D',Aff n f := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl|h
      · exact ha
      rcases List.mem_cons.mp h with rfl|h
      · exact hb
      exact aff f h
    have ins : Inv C D' (adjoin S (ba u v)) := by
      have sub {x y} (h : Same D' x y) : Same D x y := fun z hz => h z (by simp [D',hz])
      intro f hf
      rcases hf with hf | ⟨g,hg,rfl⟩
      · obtain ⟨l,hl,w⟩ := inv f hf
        exact ⟨l,hl,fun x y hc h => w x y hc (sub h)⟩
      obtain ⟨l,hl,w⟩ := inv g hg
      refine ⟨l,hl,?_⟩
      intro x y hc h
      have e1:=wa x y hc (sub h)
      have e2:=wb x y hc (sub h)
      have e3:=h a (by simp [D'])
      have e4:=h b (by simp [D'])
      have eqb : ∀ p q r s : Bool, (p ^^ q)=(r ^^ s) → r=s → p=q := by decide
      have ueq := eqb _ _ _ _ e1 e3
      have veq := eqb _ _ _ _ e2 e4
      have eq:=w x y hc (sub h)
      simp only [bx,ba,ueq,veq]
      rw [←eq]
      exact (by decide : ∀ p q b : Bool, ((p ^^ b) ^^ (q ^^ b))=(p ^^ q)) _ _ _
    obtain ⟨E,l,r,done⟩:=ih D' ins hd
    exact ⟨E,by simp [D'] at l; omega,r,done⟩

theorem actual_periods {n k} (C : List (Wire (Cube n))) {f}
    (work : Budget (withCache (Aff n) C) k f) :
    ∃ D : List (Wire (Cube n)), D.length≤2*k ∧ (∀ u∈D, Aff n u) ∧
      ∃ a, Aff n a ∧ ∀ x y, Same C x y → Same D x y → (f x ^^ f y)=(a x ^^ a y) := by
  obtain ⟨j,hj,T,r,ht⟩:=work
  have inv : Inv C [] (withCache (Aff n) C) := by
    intro f hf
    obtain ⟨a,t,ha,rfl⟩:=(span_iff _ _ _).mp hf
    refine ⟨a,ha,?_⟩; intro x y h _
    have e: enc C y = enc C x := ((same_enc C x y).mp h).symm
    obtain ⟨v,w⟩:=parity_constant C t (enc C x)
    simp only [bx,w x rfl,w y e]
    cases a x <;> cases a y <;> cases v <;> rfl
  obtain ⟨D,len,hw,w⟩:=extract_run C [] r inv (by simp)
  exact ⟨D,by simp at len;omega,hw,w _ ht⟩

#print axioms actual_periods
end C05Periods
