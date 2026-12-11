import DecoderCollision

namespace C03.Restrict
open C03.Collision C03.Decoder
variable {X R : Type} (S : Raw X R) (C : X → V)

def nullWire : Wire R := (S.z,0)
theorem ev_null (x : X) : ev S C (nullWire S) x = false := by simp [nullWire,ev,S.zero_eval,dot]

def scale (b : Bool) (u : Wire R) := if b then u else nullWire S
theorem ev_scale (b : Bool) (u : Wire R) (x : X) :
    ev S C (scale S b u) x = (b && ev S C u x) := by cases b <;> simp [scale,ev_null]

theorem recenter_offsets (q : X → Bool) (o : X) (ha : ∀ r, S.ev r o=false) (hc : C o=0)
    (hq : q o=false) (u v d : Wire R) (a b e : Bool)
    (run : ∀ x, q x = xor ((xor (ev S C u x) a) && (xor (ev S C v x) b)) (xor (ev S C d x) e)) :
    ∃ d' : Wire R, ∀ x, q x = xor ((ev S C u x) && (ev S C v x)) (ev S C d' x) := by
  have h := run o
  simp [hq,ev,ha,hc,dot] at h
  refine ⟨add S (add S d (scale S a v)) (scale S b u),?_⟩
  intro x
  rw [run,add_ev,add_ev,ev_scale,ev_scale]
  cases a <;> cases b <;> cases e <;> cases ev S C u x <;> cases ev S C v x <;> cases ev S C d x <;> simp_all

theorem dot_arg_add : ∀ a b c : V, dot a (b ^^^ c) = xor (dot a b) (dot a c) := by decide

/-- An affine family on a restricted domain, e.g. pullbacks of ordinary
raw affine functions on a five-pair domain. -/
structure AffFamily (Y : Type) where
  mem : (Y → Bool) → Prop
  const : ∀a : Bool, mem (fun _ => a)
  add : ∀{f g : Y → Bool}, mem f → mem g → mem (fun y => xor (f y) (g y))

variable {Y : Type} (A : AffFamily Y) (D : Y → Prop)
def OneSignal (p f : Y → Bool) := ∃ a, A.mem a ∧ ∃ b : Bool, ∀y, D y → f y = xor (a y) (b && p y)

theorem rawSignal (p f : Y → Bool) (hf : A.mem f) : OneSignal A D p f :=
  ⟨f,hf,false,fun _ _ => by simp⟩

theorem bitSignal (p : Y → Bool) : OneSignal A D p p :=
  ⟨fun _ => false,A.const false,true,fun _ _ => by simp⟩

theorem addSignal {p f g : Y → Bool} (hf : OneSignal A D p f) (hg : OneSignal A D p g) :
    OneSignal A D p (fun y => xor (f y) (g y)) := by
  obtain ⟨u,hu,b,eu⟩ := hf
  obtain ⟨v,hv,c,ev'⟩ := hg
  refine ⟨_,A.add hu hv,xor b c,?_⟩
  intro y hy
  dsimp only
  rw [eu y hy,ev' y hy]
  cases u y <;> cases v y <;> cases b <;> cases c <;> cases p y <;> rfl

theorem congrSignal {p f g : Y → Bool} (hf : OneSignal A D p f) (he : ∀y, D y → g y=f y) :
    OneSignal A D p g := by
  obtain ⟨u,hu,b,ee⟩ := hf
  exact ⟨u,hu,b,fun y hy => (he y hy).trans (ee y hy)⟩

theorem knownDirection (phi : Y → X) (pull : ∀ r, A.mem (fun y => S.ev r (phi y)))
    (p : Y → Bool) (u : Wire R) (e : Bool) (hu : ∀y, D y → ev S C u (phi y)=e) :
    OneSignal A D p (fun y => dot u.2 (C (phi y))) := by
  have known := rawSignal A D p _ (A.add (pull u.1) (A.const e))
  apply congrSignal A D known
  intro y hy
  have eqn := hu y hy
  unfold ev at eqn
  change _ = xor (S.ev u.1 (phi y)) e
  revert eqn
  cases S.ev u.1 (phi y) <;> cases dot u.2 (C (phi y)) <;> cases e <;> decide

/-- A single *common* residual helper suffices for every lifted wire on
the restriction, with no assumption on the remaining bits off the domain. -/
theorem two_known_reduction (phi : Y → X) (pull : ∀ r, A.mem (fun y => S.ev r (phi y)))
    (u v : Wire R) (i : ind u.2 v.2) (e f : Bool)
    (known : ∀y, D y → ev S C u (phi y)=e ∧ ev S C v (phi y)=f) :
    ∃ k : V, ∀ w : Wire R, OneSignal A D (fun y => dot k (C (phi y))) (fun y => ev S C w (phi y)) := by
  obtain ⟨k,all⟩ := independent_recovery u.2 v.2 i
  let T (a : V) := fun y => dot a (C (phi y))
  let bit := T k
  have h0 : OneSignal A D bit (T 0) := by
    apply congrSignal A D (rawSignal A D bit _ (A.const false))
    intro y _; simp [T,dot]
  have h1 : OneSignal A D bit (T u.2) := knownDirection S C A D phi pull bit u e (fun y d => (known y d).1)
  have h2 : OneSignal A D bit (T v.2) := knownDirection S C A D phi pull bit v f (fun y d => (known y d).2)
  have h3 : OneSignal A D bit (T k) := bitSignal A D bit
  have comb {a b : V} (ha : OneSignal A D bit (T a)) (hb : OneSignal A D bit (T b)) :
      OneSignal A D bit (T (a ^^^ b)) := by
    apply congrSignal A D (addSignal A D ha hb)
    exact fun y _ => dot_xor _ _ _
  refine ⟨k,?_⟩
  intro w
  have h : OneSignal A D bit (T w.2) := by
    rcases all w.2 with g|g|g|g|g|g|g|g <;> rw [g]
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact comb h1 h2
    · exact comb h1 h3
    · exact comb h2 h3
    · exact comb (comb h1 h2) h3
  exact addSignal A D (rawSignal A D bit _ (pull w.1)) h

/-- All given one-AND decoders transfer to one and the same surviving
cached bit. The statement quantifies over any number of original targets. -/
theorem family_restriction {I : Type} (phi : Y → X) (pull : ∀ r, A.mem (fun y => S.ev r (phi y)))
    (u v : Wire R) (i : ind u.2 v.2) (e f : Bool)
    (known : ∀y, D y → ev S C u (phi y)=e ∧ ev S C v (phi y)=f)
    (q : I → X → Bool) (gates : ∀ s, ∃ a b d : Wire R,
      ∀x, q s x = xor ((ev S C a x) && (ev S C b x)) (ev S C d x)) :
    ∃ p : Y → Bool, ∀s, ∃ a b d : Y → Bool, OneSignal A D p a ∧ OneSignal A D p b ∧
      OneSignal A D p d ∧ ∀y, D y → q s (phi y) = xor ((a y) && (b y)) (d y) := by
  obtain ⟨k,hk⟩ := two_known_reduction S C A D phi pull u v i e f known
  refine ⟨fun y => dot k (C (phi y)),?_⟩
  intro s
  obtain ⟨a,b,d,h⟩ := gates s
  exact ⟨_,_,_,hk a,hk b,hk d,fun y _ => h (phi y)⟩

#print axioms recenter_offsets
#print axioms family_restriction
end C03.Restrict
