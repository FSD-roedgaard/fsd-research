import Eliminate

/-! Substitution for a charged gate. The residual space S tracks which
    directions of the extra input y remain available. Offsets in H are
    obtained for free from the retained prefix of the original circuit. -/
namespace C07Elim
open Finset
open scoped Classical

variable {ι X O : Type}

private structure Space (S : Finset (Wire ι)) : Prop where
  nil : zero ∈ S
  xor : ∀ {s t}, s ∈ S → t ∈ S → bx s t ∈ S

/-- On the surviving section, each currently available wire has a
    part computed in the prefix and a fixed linear part in s. -/
private def Rep (V : Wire X → Prop) (S : Finset (Wire ι)) (H : X → Wire ι)
    (f : Wire (X × Wire ι)) : Prop :=
  ∃ u l, V u ∧ Lin l ∧ ∀ x, ∀ s ∈ S, f (x,bx (H x) s) = (u x ^^ l s)

private theorem rep_add {V : Wire X → Prop} {S : Finset (Wire ι)} {H : X → Wire ι}
    {f g} (cv : Closed V) (hf : Rep V S H f) (hg : Rep V S H g) : Rep V S H (bx f g) := by
  obtain ⟨u,l,hu,hl,ef⟩ := hf
  obtain ⟨v,t,hv,ht,eg⟩ := hg
  refine ⟨bx u v,bx l t,cv.xor hu hv,⟨?_,?_⟩,?_⟩
  · simp [bx,hl.nil,ht.nil]
  · intro a b
    simp only [bx,hl.xor,ht.xor]
    exact exchange .. 
  · intro x a ha
    change (f _ ^^ g _) = _
    rw [ef x a ha,eg x a ha]
    exact exchange ..

private theorem rep_fixed {V : Wire X → Prop} {S : Finset (Wire ι)} {H : X → Wire ι}
    {f u} (hu : V u) (e : ∀ x, ∀ s ∈ S, f (x,bx (H x) s) = u x) : Rep V S H f := by
  refine ⟨u,zero,hu,⟨rfl,by intros; rfl⟩,?_⟩
  intro x s hs
  simp only [e x s hs,zero,Bool.xor_false]

private theorem half {S : Finset (Wire ι)} (ss : Space S)
    {l : Wire (Wire ι)} (hl : Lin l) {a} (ha : a ∈ S) (hp : l a = true) :
    ∃ K : Finset (Wire ι), Space K ∧ K ⊆ S ∧ S.card = K.card*2 ∧ ∀ s ∈ K, l s = false := by
  let K := S.filter (fun s => l s = false)
  have mem (s) : s ∈ K ↔ s ∈ S ∧ l s = false := mem_filter
  have sub : K ⊆ S := filter_subset _ _
  have inv (s) : bx (bx s a) a = s := by
    funext i
    simp only [bx,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have e : K.card = (S \ K).card := by
    refine card_bij (fun s _ => bx s a) ?_ ?_ ?_
    · intro s hs
      obtain ⟨m,n⟩ := (mem s).mp hs
      apply mem_sdiff.mpr
      refine ⟨ss.xor m ha,?_⟩
      simp [mem,hl.xor,n,hp]
    · intro s _ t _ h
      simpa only [inv] using congrArg (fun y => bx y a) h
    · intro t ht
      obtain ⟨m,n⟩ := mem_sdiff.mp ht
      have nt : l t = true := by simpa [mem,m] using n
      refine ⟨bx t a,(mem _).mpr ⟨ss.xor m ha,?_⟩,inv t⟩
      simp [hl.xor,nt,hp]
  refine ⟨K,⟨(mem _).mpr ⟨ss.nil,hl.nil⟩,?_⟩,sub,?_,fun s h => ((mem s).mp h).2⟩
  · intro s t hs ht
    refine (mem _).mpr ⟨ss.xor (sub hs) (sub ht),?_⟩
    simp [hl.xor,((mem s).mp hs).2,((mem t).mp ht).2]
  · rw [Nat.mul_two, e] 
    have h := card_sdiff_add_card_eq_card sub
    omega

private def Rigid (V : Wire X → Prop) (S : Finset (Wire ι)) (H : X → Wire ι)
    (f : Wire (X × Wire ι)) : Prop :=
  ∃ u, V u ∧ ∀ x, ∀ s ∈ S, f (x,bx (H x) s) = u x

private def Trim (V : Wire X → Prop) (S : Finset (Wire ι)) (H : X → Wire ι)
    (f : Wire (X × Wire ι)) : Prop :=
  ∃ K : Finset (Wire ι), ∃ H' : X → Wire ι, Space K ∧ S.card = K.card*2 ∧
    Coords V H' ∧ (∀ g, Rep V S H g → Rep V K H' g) ∧
    ∀ x, ∀ s ∈ K, f (x,bx (H' x) s) = false

private theorem split_operand {V : Wire X → Prop} {S : Finset (Wire ι)} {H : X → Wire ι}
    {f} (cv : Closed V) (ss : Space S) (ch : Coords V H) (rf : Rep V S H f) :
    Rigid V S H f ∨ Trim V S H f := by
  obtain ⟨u,l,hu,hl,ef⟩ := rf
  by_cases ea : ∃ a ∈ S, l a = true
  · obtain ⟨a,ha,hp⟩ := ea
    obtain ⟨K,sk,sub,card,ker⟩ := half ss hl ha hp
    let v : X → Wire ι := fun x => if u x then a else zero
    let H' : X → Wire ι := fun x => bx (H x) (v x)
    have cvv (i) : V (fun x => v x i) := by
      by_cases e : a i = true
      · have e' : (fun x => v x i) = u := by
          funext x
          simp only [v]
          cases u x <;> simp [zero,e]
        rw [e']; exact hu
      · have e' : (fun x => v x i) = zero := by
          funext x
          simp only [v]
          cases u x <;> simp [zero,Bool.eq_false_of_not_eq_true e]
        rw [e']; exact cv.nil
    have move (x s) : bx (H' x) s = bx (H x) (bx (v x) s) := by
      funext i; exact Bool.xor_assoc .. 
    have vm (x) : v x ∈ S := by unfold v; split; exact ha; exact ss.nil
    refine Or.inr ⟨K,H',sk,card,fun i => cv.xor (ch i) (cvv i),?_,?_⟩
    · rintro g ⟨w,t,hw,ht,eg⟩
      have hadj : V (fun x => t (v x)) := by
        by_cases e : t a = true
        · have e' : (fun x => t (v x)) = u := by
            funext x
            simp only [v]
            cases u x <;> simp [ht.nil,e]
          rw [e']; exact hu
        · have e' : (fun x => t (v x)) = zero := by
            funext x
            simp only [v]
            cases u x <;> simp [ht.nil,Bool.eq_false_of_not_eq_true e,zero]
          rw [e']; exact cv.nil
      refine ⟨_,t,cv.xor hw hadj,ht,?_⟩
      intro x s hs
      rw [move,eg x _ (ss.xor (vm x) (sub hs)),ht.xor]
      exact (Bool.xor_assoc ..).symm
    · intro x s hs
      rw [move,ef x _ (ss.xor (vm x) (sub hs)),hl.xor,ker _ hs]
      simp only [v]
      cases u x <;> simp [hl.nil,hp]
  · refine Or.inl ⟨u,hu,?_⟩
    intro x s hs
    rw [ef x s hs, Bool.eq_false_of_not_eq_true (fun e => ea ⟨s,hs,e⟩), Bool.xor_false]

private theorem trim_product {V : Wire X → Prop} {S : Finset (Wire ι)} {H : X → Wire ι}
    {a b} (h : Trim V S H a ∨ Trim V S H b) : Trim V S H (ba a b) := by
  rcases h with ⟨K,H',sk,card,ch,lift,kill⟩ | ⟨K,H',sk,card,ch,lift,kill⟩
  · exact ⟨K,H',sk,card,ch,lift,by intro x s hs; simp [ba,kill x s hs]⟩
  · exact ⟨K,H',sk,card,ch,lift,by intro x s hs; simp [ba,kill x s hs]⟩

private theorem eliminate_aux {V : Wire X → Prop} {S : Finset (Wire ι)}
    {H : X → Wire ι} {U T k} (r : Run U k T) (cv : Closed V) (ss : Space S)
    (ch : Coords V H) (reps : ∀ f, U f → Rep V S H f) :
    ∃ t d W, ∃ S' : Finset (Wire ι), ∃ H' : X → Wire ι, t+d=k ∧ S'.card*2^d=S.card ∧
      Run V t W ∧ Coords W H' ∧ Space S' ∧ ∀ f, T f → Rep W S' H' f := by
  induction r generalizing V H S with
  | nil => exact ⟨0,0,V,S,H,rfl,by simp,.nil _,ch,ss,reps⟩
  | @next U T k a b ha hb tail ih =>
    by_cases trim : Trim V S H a ∨ Trim V S H b
    · obtain ⟨K,H',sk,card,ch',lift,kill⟩ := trim_product trim
      have h : ∀ f, adjoin U (ba a b) f → Rep V K H' f := by
        rintro f (hf | ⟨g,hg,rfl⟩)
        · exact lift f (reps f hf)
        · exact rep_add cv (lift g (reps g hg)) (rep_fixed cv.nil kill)
      obtain ⟨t,d,W,S',H'',e1,e2,run,endC,gc,done⟩ := ih cv sk ch' h
      refine ⟨t,d+1,W,S',H'',by omega,?_,run,endC,gc,done⟩
      rw [card,←e2,pow_succ,Nat.mul_assoc]
    · obtain ⟨u,hu,ea⟩ := (split_operand cv ss ch (reps _ ha)).resolve_right
        (fun e => trim (Or.inl e))
      obtain ⟨v,hv,eb⟩ := (split_operand cv ss ch (reps _ hb)).resolve_right
        (fun e => trim (Or.inr e))
      let V' := adjoin V (ba u v)
      have cv' : Closed V' := adjoinClosed cv _
      have ch' : Coords V' H := fun i => Or.inl (ch i)
      have lift : ∀ f, U f → Rep V' S H f := by
        intro f hf
        obtain ⟨w,l,hw,hl,e⟩ := reps f hf
        exact ⟨w,l,Or.inl hw,hl,e⟩
      have hg : V' (ba u v) := by
        refine Or.inr ⟨zero,cv.nil,?_⟩
        funext x; simp [bx,zero]
      have h : ∀ f, adjoin U (ba a b) f → Rep V' S H f := by
        rintro f (hf | ⟨g,hw,rfl⟩)
        · exact lift f hf
        · apply rep_add cv' (lift g hw)
          apply rep_fixed hg
          intro x s hs; simp only [ba,ea x s hs,eb x s hs]
      obtain ⟨t,d,W,S',H'',e1,e2,run,endC,gc,done⟩ := ih cv' ss ch' h
      exact ⟨t+1,d,W,S',H'',by omega,e2,.next hu hv run,endC,gc,done⟩

/-- Even without any independence hypothesis on the outputs, d discarded
ANDs retain exactly a 2^(-d) fraction of the second input directions.
All resulting output slopes in those directions are linear and public. -/
theorem restrict_run [Fintype ι] {V : Wire X → Prop} {T k}
    (cv : Closed V) (r : Run (Lift (ι := ι) V) k T) :
    ∃ t d W, ∃ S : Finset (Wire ι), ∃ H : X → Wire ι, t+d=k ∧
      S.card * 2^d = 2^(Fintype.card ι) ∧ Run V t W ∧ Coords W H ∧
      zero ∈ S ∧ (∀ s∈S, ∀ y∈S, bx s y ∈ S) ∧ ∀ f, T f →
      ∃ w l, W w ∧ Lin l ∧ ∀ x, ∀ s∈S, f (x,bx (H x) s) = (w x ^^ l s) := by
  let S : Finset (Wire ι) := univ
  have full : Space S := ⟨mem_univ _,fun {_ _} _ _ => mem_univ _⟩
  have rep : ∀ f, Lift V f → Rep V S (fun _ => zero) f := by
    rintro f ⟨u,l,hu,hl,e⟩
    refine ⟨u,l,hu,hl,?_⟩
    intro x s _
    rw [e]
    have eqn : bx zero s = s := by funext i; simp [bx,zero]
    rw [eqn]
  obtain ⟨t,d,W,K,H,h,hd,r',ch,sk,ans⟩ := eliminate_aux r cv full (fun _ => cv.nil) rep
  have card : S.card = 2 ^ Fintype.card ι := by simp [S,Wire,Fintype.card_pi]
  exact ⟨t,d,W,K,H,h,hd.trans card,r',ch,sk.nil,fun _ hs _ hy => sk.xor hs hy,ans⟩

#print axioms restrict_run

/-- Eliminate all the indexed extra coordinates from a shared-output
    circuit without an affine-linear period in any extra direction. -/
theorem eliminate [Fintype ι] {V : Wire X → Prop} {F : O → Wire (X × Wire ι)} {T k}
    (cv : Closed V) (useF : Uses F) (r : Run (Lift V) k T) (out : ∀ o, T (F o)) :
    ∃ t W, ∃ H : X → Wire ι, t + Fintype.card ι = k ∧ Run V t W ∧
      Coords W H ∧ ∀ o, W (fun x => F o (x,H x)) := by
  obtain ⟨t,d,W,S,H,h,hd,r',ch,nilS,_,reps⟩ := restrict_run cv r
  have leading : ∀ x, bx (H x) zero = H x := by intro x; funext i; simp [bx,zero]
  have e : S = {zero} := by
    ext s
    rw [mem_singleton]
    constructor
    · intro hs
      apply useF H s
      intro o
      obtain ⟨u,l,_,hl,eqn⟩ := reps _ (out o)
      refine ⟨l s,?_⟩
      intro x
      have e0 := eqn x zero nilS
      rw [leading,hl.nil,Bool.xor_false] at e0
      rw [e0,eqn x s hs]
    · rintro rfl; exact nilS
  rw [e,card_singleton,one_mul] at hd
  have de : d = Fintype.card ι := Nat.pow_right_injective (a := 2) (by decide) hd
  rw [de] at h
  refine ⟨t,W,H,h,r',ch,?_⟩
  intro o
  obtain ⟨u,l,hu,hl,eqn⟩ := reps _ (out o)
  have eu : (fun x => F o (x,H x)) = u := by
    funext x
    have e0 := eqn x zero nilS
    rwa [leading,hl.nil,Bool.xor_false] at e0
  rw [eu]; exact hu

#print axioms eliminate

theorem dot_linear [Fintype ι] (x : Wire ι) : Lin (dot x) := by
  constructor
  · unfold dot
    induction (univ : Finset ι).toList with
    | nil => rfl
    | cons i l ih => simp [zero] at ih ⊢
  · intro s t
    unfold dot
    induction (univ : Finset ι).toList with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldr_cons,ih]
      rw [← exchange]
      have split : (x i && bx s t i) = ((x i && s i) ^^ (x i && t i)) := by
        unfold bx; cases x i <;> rfl
      rw [split]

theorem dot_zero [Fintype ι] (s : Wire ι) : dot zero s = false := by
  unfold dot
  induction (univ : Finset ι).toList with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons,zero,Bool.false_and,Bool.false_xor] at ih ⊢; exact ih

noncomputable def unitAt (i : ι) : Wire ι := fun j => decide (j=i)

theorem dot_unit [Fintype ι] (s : Wire ι) (i : ι) : dot (unitAt i) s = s i := by
  have step (l : List ι) (nd : l.Nodup) :
      l.foldr (fun j a => ((unitAt i j && s j) ^^ a)) false = if i ∈ l then s i else false := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hj,hs⟩ := List.nodup_cons.mp nd
      rw [List.foldr_cons,ih hs]
      by_cases e : j=i
      · subst j; simp [unitAt,hj]
      · simp [unitAt,e,Ne.symm e]
  rw [dot,step _ (nodup_toList _)]
  simp

theorem ip_uses [Fintype ι] (h : Wire (Wire ι)) :
    Uses (fun _ : Unit => ip h) := by
  intro H s hs
  obtain ⟨b,e⟩ := hs ()
  have u (x : Wire ι) : dot x s = b := by
    have p := e x
    simp only [ip,(dot_linear x).xor,←Bool.xor_assoc] at p
    exact Bool.xor_right_inj.mp p
  have z := u zero
  rw [dot_zero] at z
  funext i
  rw [← dot_unit s i, u, ← z]; rfl

theorem eliminate_ip [Fintype ι] {V : Wire (Wire ι) → Prop} {h : Wire (Wire ι)} {T k}
    (cv : Closed V) (r : Run (Lift V) k T) (out : T (ip h)) :
    ∃ t W, ∃ H : Wire ι → Wire ι, t + Fintype.card ι = k ∧ Run V t W ∧
      Coords W H ∧ W (fun x => h x ^^ dot x (H x)) := by
  obtain ⟨t,W,H,eqn,run,ch,hf⟩ := eliminate cv (ip_uses h) r (fun _ => out)
  exact ⟨t,W,H,eqn,run,ch,hf ()⟩

#print axioms eliminate_ip
end C07Elim
