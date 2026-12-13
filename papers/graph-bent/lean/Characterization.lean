import GateElimination

/-! An exact residual characterization with free coefficient wires,
and the general y-affine lower bound for finite families of outputs. -/

namespace C07Elim
open Finset
open scoped Classical

variable {ι X O : Type}

theorem carry {V W : Wire X → Prop} {k} (r : Run V k W) {f} (hf : V f) : W f := by
  induction r with
  | nil => exact hf
  | next _ _ _ ih => exact ih (Or.inl hf)

theorem concatenate {U V W : Wire X → Prop} {k j} (r : Run U k V) (s : Run V j W) :
    Run U (k+j) W := by
  induction r with
  | nil => simpa using s
  | next ha hb _ ih =>
    rw [Nat.succ_add]
    exact .next ha hb (ih s)

private theorem lifted {Z : Type} (p : Z → X) {V W : Wire X → Prop} {U : Wire Z → Prop}
    {k} (r : Run V k W) (inc : ∀ f, V f → U (fun z => f (p z))) :
    ∃ T, Run U k T ∧ ∀ f, W f → T (fun z => f (p z)) := by
  induction r generalizing U with
  | nil => exact ⟨_,.nil _,inc⟩
  | @next S W k a b ha hb _ ih =>
    have hit : ∀ f, adjoin S (ba a b) f →
        adjoin U (ba (fun z => a (p z)) (fun z => b (p z))) (fun z => f (p z)) := by
      rintro f (hf | ⟨g,hg,rfl⟩)
      · exact Or.inl (inc f hf)
      · exact Or.inr ⟨_,inc g hg,rfl⟩
    obtain ⟨T,s,last⟩ := ih hit
    exact ⟨T,.next (inc _ ha) (inc _ hb) s,last⟩

private theorem liftClosed {V : Wire X → Prop} (cv : Closed V) :
    Closed (Lift (ι := ι) V) := by
  constructor
  · exact ⟨_,zero,cv.nil,⟨rfl,by intros; rfl⟩,fun _ _ => rfl⟩
  · rintro f g ⟨u,l,hu,hl,ef⟩ ⟨v,t,hv,ht,eg⟩
    refine ⟨_,bx l t,cv.xor hu hv,⟨?_,?_⟩,?_⟩
    · simp [bx,hl.nil,ht.nil]
    · intro s p; simp only [bx,hl.xor,ht.xor]; exact exchange ..
    · intro x y
      change (f _ ^^ g _) = _
      rw [ef,eg]; exact exchange ..

private theorem synthesize_list (l : List ι) {V : Wire X → Prop} (cv : Closed V)
    {u v : X → Wire ι} (hu : Coords V u) (hv : Coords V v) :
    ∃ W, Run V l.length W ∧
      W (fun x => l.foldr (fun i a => ((u x i && v x i) ^^ a)) false) := by
  induction l generalizing V with
  | nil => exact ⟨V,.nil V,cv.nil⟩
  | cons i l ih =>
    let a := fun x => u x i
    let b := fun x => v x i
    have cw := adjoinClosed cv (ba a b)
    have h1 : Coords (adjoin V (ba a b)) u := fun i => Or.inl (hu i)
    have h2 : Coords (adjoin V (ba a b)) v := fun i => Or.inl (hv i)
    obtain ⟨W,run,ans⟩ := ih cw h1 h2
    have has : adjoin V (ba a b) (ba a b) := by
      refine Or.inr ⟨zero,cv.nil,?_⟩
      funext x; simp [bx,zero]
    exact ⟨W,.next (hu i) (hv i) run,(runClosed run cw).xor (carry run has) ans⟩

theorem synthesize_dot [Fintype ι] {V : Wire X → Prop} (cv : Closed V)
    {u v : X → Wire ι} (hu : Coords V u) (hv : Coords V v) :
    ∃ W, Run V (Fintype.card ι) W ∧ W (fun x => dot (u x) (v x)) := by
  simpa only [length_toList,card_univ,dot] using
    synthesize_list (univ : Finset ι).toList cv hu hv

/-- A vector-valued affine target in the second input. Coefficients may depend
    nonlinearly on the first input. -/
noncomputable def family [Fintype ι] (A : O → X → Wire ι) (h : O → Wire X) :
    O → Wire (X × Wire ι) := fun o p => h o p.1 ^^ dot (A o p.1) p.2

def Separated [Fintype ι] (A : O → X → Wire ι) : Prop :=
  ∀ s, (∀ o, ∃ b, ∀ x, dot (A o x) s = b) → s = zero

theorem family_uses [Fintype ι] {A : O → X → Wire ι} (h : O → Wire X)
    (sep : Separated A) : Uses (family A h) := by
  intro H s hs
  apply sep s
  intro o
  obtain ⟨b,e⟩ := hs o
  refine ⟨b,?_⟩
  intro x
  have p := e x
  simp only [family,(dot_linear (A o x)).xor,←Bool.xor_assoc] at p
  exact Bool.xor_right_inj.mp p

theorem eliminate_family [Fintype ι] {A : O → X → Wire ι} {h : O → Wire X}
    {V : Wire X → Prop} {T k} (cv : Closed V) (sep : Separated A)
    (r : Run (Lift V) k T) (out : ∀ o, T (family A h o)) :
    ∃ t W, ∃ H : X → Wire ι, t + Fintype.card ι = k ∧ Run V t W ∧
      Coords W H ∧ ∀ o, W (fun x => h o x ^^ dot (A o x) (H x)) :=
  eliminate cv (family_uses h sep) r out

theorem synthesize_inner [Fintype ι] {V W : Wire X → Prop} {t}
    {a H : X → Wire ι} {h : Wire X} (cv : Closed V) (r : Run V t W)
    (ca : Coords W a) (ch : Coords W H) (ans : W (fun x => h x ^^ dot (a x) (H x))) :
    ∃ T, Run (Lift (ι:=ι) V) (t+Fintype.card ι) T ∧
      T (fun p : X × Wire ι => h p.1 ^^ dot (a p.1) p.2) := by
  have inc : ∀ f, V f → Lift (ι:=ι) V (fun z => f z.1) := by
    intro f hf
    exact ⟨f,zero,hf,⟨rfl,by intros; rfl⟩,by intros; simp [zero]⟩
  obtain ⟨U,s,lift⟩ := lifted Prod.fst r inc
  have cu := runClosed s (liftClosed cv)
  have hasY : Coords U (fun z => z.2) := by
    intro i
    exact carry s ⟨zero,fun y => y i,cv.nil,⟨rfl,by intros; rfl⟩,by intros; simp [zero]⟩
  have hasA : Coords U (fun z => a z.1) := fun i => lift _ (ca i)
  have hasB : Coords U (fun z => bx (H z.1) z.2) :=
    fun i => cu.xor (lift _ (ch i)) (hasY i)
  obtain ⟨T,u,o⟩ := synthesize_dot cu hasA hasB
  have both := (runClosed u cu).xor (carry u (lift _ ans)) o
  refine ⟨T,concatenate s u,?_⟩
  change T (fun p => (h p.1 ^^ dot (a p.1) (H p.1)) ^^ dot (a p.1) (bx (H p.1) p.2)) at both
  have cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
    cases a <;> cases b <;> cases c <;> rfl
  simpa only [(dot_linear _).xor,cancel] using both

theorem synthesize_ip [Fintype ι] {V W : Wire (Wire ι) → Prop} {t}
    {H : Wire ι → Wire ι} {h : Wire (Wire ι)} (cv : Closed V) (cx : ∀ i, V (fun x => x i))
    (r : Run V t W) (ch : Coords W H) (ans : W (fun x => h x ^^ dot x (H x))) :
    ∃ T, Run (Lift V) (t+Fintype.card ι) T ∧ T (ip h) :=
  synthesize_inner (a:=fun x => x) cv r (fun i => carry r (cx i)) ch ans

#print axioms eliminate_family
#print axioms synthesize_ip
end C07Elim
