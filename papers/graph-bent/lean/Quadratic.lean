import GateElimination
import Filtered

/-! A cardinal lower bound on the number of gate outputs, with an
    extension to algorithms permitting an arbitrary quadratic readout. -/
namespace C07Elim
open Finset C07Poly
open scoped Classical

variable {ι X : Type}

private theorem cosets {V W : Wire X → Prop} {t} (r : Run V t W) :
    ∃ B : Finset (Wire X), B.card ≤ 2^t ∧ ∀ f, W f → ∃ b ∈ B, V (bx f b) := by
  induction r with
  | nil =>
    refine ⟨{zero},by simp,?_⟩
    intro f hf
    have e : bx f zero = f := by funext x; simp [bx,zero]
    exact ⟨zero,mem_singleton_self _,by rw [e]; exact hf⟩
  | @next U T k a b ha hb r ih =>
    obtain ⟨B,hB,cover⟩ := ih
    let h := ba a b
    let D := B.image (fun c => bx c h)
    refine ⟨B ∪ D,?_,?_⟩
    · have le : D.card ≤ B.card := card_image_le
      rw [pow_succ,Nat.mul_two]
      exact (card_union_le B D).trans (Nat.add_le_add hB (le.trans hB))
    · intro f hf
      obtain ⟨c,hc,mem⟩ := cover f hf
      rcases mem with mem|⟨g,hg,e⟩
      · exact ⟨c,mem_union_left _ hc,mem⟩
      · have eqn : bx f (bx c h) = g := by
          have e' : bx (bx f c) h = bx (bx g h) h := congrArg (fun y => bx y h) e
          simpa only [show ∀ u v w : Wire X, bx (bx u v) w = bx u (bx v w) from
            by intro u v w; funext x; exact Bool.xor_assoc ..,
            show bx h h = zero from by funext x; simp [bx,zero],
            show bx g zero = g from by funext x; simp [bx,zero]] using e'
        exact ⟨bx c h,mem_union_right _ (mem_image_of_mem _ hc),by rw [eqn]; exact hg⟩

theorem independent_limit {I : Type} {V W : Wire X → Prop} {t} (cv : Closed V)
    (r : Run V t W) (S : Finset I) (p : I → Wire X) (mem : ∀ i ∈ S, W (p i))
    (sep : ∀ i ∈ S, ∀ j ∈ S, V (bx (p i) (p j)) → i=j) : S.card ≤ 2^t := by
  obtain ⟨B,hB,cover⟩ := cosets r
  have pick (i : {i // i ∈ S}) : ∃ b : {b // b ∈ B}, V (bx (p i.val) b.val) := by
    obtain ⟨b,hb,hv⟩ := cover (p i.val) (mem i.val i.property)
    exact ⟨⟨b,hb⟩,hv⟩
  choose f hf using pick
  apply le_trans _ hB
  apply card_le_card_of_injective (f:=f)
  intro i j e
  apply Subtype.ext
  apply sep i.val i.property j.val j.property
  have hi := hf i
  rw [e] at hi
  have h := cv.xor hi (hf j)
  have eqn : bx (bx (p i.val) (f j).val) (bx (p j.val) (f j).val) =
      bx (p i.val) (p j.val) := by
    funext x
    simp only [bx]
    rw [exchange,Bool.xor_self,Bool.xor_false]
  rwa [eqn] at h

#print axioms independent_limit

private theorem degree_zero {T : Wire X → Prop} {d f} (pf : Poly T d f) (hd : d=0) :
    ∃ b : Bool, ∀ x, f x = b := by
  induction pf with
  | const d b => exact ⟨b,fun _ => rfl⟩
  | add _ _ i j =>
    obtain ⟨a,ha⟩ := i hd
    obtain ⟨b,hb⟩ := j hd
    exact ⟨a ^^ b,by intro x; simp only [bx,ha,hb]⟩
  | up | times => omega

private theorem constants {W : Wire X → Prop} (cw : Closed W)
    (hc : W (fun _ => true)) (b : Bool) : W (fun _ => b) := by
  cases b
  · exact cw.nil
  · exact hc

private theorem degree_one {T : Wire (X × Wire ι) → Prop} {W : Wire X → Prop}
    {H : X → Wire ι} {S : Finset (Wire ι)} {d f} (cw : Closed W) (hc : W (fun _ => true))
    (ans : ∀ a, T a → ∃ w l, W w ∧ Lin l ∧ ∀ x, ∀ s∈S, a (x,bx (H x) s) = (w x ^^ l s))
    (pf : Poly T d f) (hd : d ≤ 1) :
    ∃ w l, W w ∧ Lin l ∧ ∀ x, ∀ s∈S, f (x,bx (H x) s) = (w x ^^ l s) := by
  induction pf with
  | const d b =>
    exact ⟨_,zero,constants cw hc b,⟨rfl,by intros; rfl⟩,by intros; simp [zero]⟩
  | add _ _ i j =>
    obtain ⟨a,l,ha,hl,ea⟩ := i hd
    obtain ⟨b,m,hb,hm,eb⟩ := j hd
    refine ⟨_,bx l m,cw.xor ha hb,⟨?_,?_⟩,?_⟩
    · simp [bx,hl.nil,hm.nil]
    · intro s t; simp only [bx,hl.xor,hm.xor]; exact exchange ..
    · intro x s hs
      simp only [bx,ea x s hs,eb x s hs]
      exact exchange ..
  | up _ ih => exact ih (by omega)
  | @times d g a ha p ih =>
    obtain ⟨b,e⟩ := degree_zero p (by omega)
    cases b
    · exact ⟨zero,zero,cw.nil,⟨rfl,by intros; rfl⟩,by intros; simp [ba,e,zero]⟩
    · have eqn : ba a g = a := by funext z; simp [ba,e]
      rw [eqn]
      exact ans a ha

private theorem quadratic_aux {T : Wire (X × Wire ι) → Prop} {W : Wire X → Prop}
    {H : X → Wire ι} {S : Finset (Wire ι)} {d f} (cw : Closed W) (hc : W (fun _ => true))
    (nilS : zero ∈ S)
    (ans : ∀ a, T a → ∃ w l, W w ∧ Lin l ∧ ∀ x, ∀ s∈S, a (x,bx (H x) s) = (w x ^^ l s))
    (pf : Poly T d f) (hd : d ≤ 2) (s : Wire ι) (hs : s ∈ S) :
    W (fun x => f (x,bx (H x) s) ^^ f (x,H x)) := by
  induction pf with
  | const d b => simp only [Bool.xor_self]; exact cw.nil
  | @add d f g _ _ i j =>
    have e : (fun x => bx f g (x,bx (H x) s) ^^ bx f g (x,H x)) =
        bx (fun x => f (x,bx (H x) s) ^^ f (x,H x))
          (fun x => g (x,bx (H x) s) ^^ g (x,H x)) := by
      funext x; exact exchange ..
    rw [e]
    exact cw.xor (i hd) (j hd)
  | up _ i => exact i (by omega)
  | @times d g a ha p _ =>
    obtain ⟨u,l,hu,hl,eu⟩ := ans a ha
    obtain ⟨v,m,hv,hm,ev⟩ := degree_one cw hc ans p (by omega)
    have step (a b c d : Bool) :
        (((a ^^ b) && (c ^^ d)) ^^ (a && c)) = (((a && d) ^^ (c && b)) ^^ (b && d)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have eqn : (fun x => ba a g (x,bx (H x) s) ^^ ba a g (x,H x)) =
        bx (bx (fun x => u x && m s) (fun x => v x && l s)) (fun _ => l s && m s) := by
      funext x
      have ez : bx (H x) zero = H x := by funext i; simp [bx,zero]
      have u0 := eu x zero nilS
      have v0 := ev x zero nilS
      rw [ez,hl.nil,Bool.xor_false] at u0
      rw [ez,hm.nil,Bool.xor_false] at v0
      simp only [ba,eu x s hs,ev x s hs,u0,v0]
      exact step ..
    have scalar {b : Bool} {w} (hw : W w) : W (fun x => w x && b) := by
      cases b
      · simp only [Bool.and_false]; exact cw.nil
      · simpa using hw
    rw [eqn]
    exact cw.xor (cw.xor (scalar hu) (scalar hv)) (constants cw hc _)

theorem quadratic_diff {T : Wire (X × Wire ι) → Prop} {W : Wire X → Prop}
    {H : X → Wire ι} {S : Finset (Wire ι)} {f} (cw : Closed W) (hc : W (fun _ => true))
    (nilS : zero ∈ S)
    (ans : ∀ a, T a → ∃ w l, W w ∧ Lin l ∧ ∀ x, ∀ s∈S, a (x,bx (H x) s) = (w x ^^ l s))
    (pf : Poly T 2 f) (s : Wire ι) (hs : s ∈ S) :
    W (fun x => f (x,bx (H x) s) ^^ f (x,H x)) :=
  quadratic_aux cw hc nilS ans pf le_rfl s hs

#print axioms quadratic_diff
end C07Elim
