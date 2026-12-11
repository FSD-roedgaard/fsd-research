import ActualCircuits

namespace C03.Pivot
open C01
abbrev RawX (m : Nat) := Cube (pairN m)

/-- A site chooses one of m+1 complete pairs. -/
inductive Site : Nat → Type
  | head (m : Nat) : Site m
  | tail {m : Nat} (s : Site m) : Site (m+1)

def insert : {m : Nat} → Site m → Bool → Bool → RawX m → RawX (m+1)
  | _, .head _, a,b,x => (a,b,x)
  | _, .tail s, a,b,(i,j,x) => (i,j,insert s a b x)

def erase : {m : Nat} → Site m → Cube (m+1) → Cube m
  | _, .head _, (_,t) => t
  | _, .tail s, (i,t) => (i,erase s t)

def put : {m : Nat} → Site m → Cube m → Cube (m+1)
  | _, .head _, t => (false,t)
  | _, .tail s, (i,t) => (i,put s t)

theorem erase_put {m} (s : Site m) (t : Cube m) : erase s (put s t)=t := by
  induction s with
  | head => rfl
  | tail s ih => obtain ⟨i,t⟩ := t; exact congrArg (fun z => (i,z)) (ih t)

theorem erase_weight {m} (s : Site m) (t : Cube (m+1)) :
    active (m+1) t ≤ active m (erase s t)+1 := by
  induction s with
  | head => obtain ⟨i,t⟩ := t; cases i <;> simp [erase,active, Nat.add_comm]
  | tail s ih => obtain ⟨i,t⟩ := t; have h := ih t; cases i <;> simp [erase,active] <;> omega

theorem insert_query {m} (s : Site m) (t : Cube (m+1)) (a b : Bool) (h : (a&&b)=false) (x : RawX m) :
    pairQ (m+1) t (insert s a b x) = pairQ m (erase s t) x := by
  induction s with
  | head =>
    obtain ⟨c,t⟩ := t
    cases c <;> cases a <;> cases b <;> simp_all [insert,erase,pairQ]
  | tail s ih =>
    obtain ⟨i,j,x⟩ := x
    obtain ⟨c,t⟩ := t
    simp only [insert,erase,pairQ]
    rw [ih t x]

theorem triple_aff {n} (u v : Bool) (f : Cube n → Bool) (hf : Aff n f) :
    Aff (n+2) (fun x => xor (u && x.1) (xor (v && x.2.1) (f x.2.2))) :=
  ⟨u,fun x => xor (v && x.1) (f x.2),⟨v,f,hf,fun _ _ => rfl⟩,fun _ _ => rfl⟩

/-- Coefficients of both inserted coordinates and the affine remainder. -/
theorem insert_aff_coeff {m} (s : Site m) (f : RawX (m+1) → Bool) (hf : Aff _ f) :
    ∃ u v : Bool, ∃ g : RawX m → Bool, Aff _ g ∧ ∀ a b x,
    f (insert s a b x) = xor (u&&a) (xor (v&&b) (g x)) := by
  induction s with
  | head =>
    obtain ⟨i,pg,hp,h1⟩ := hf
    obtain ⟨j,g,hg,h2⟩ := hp
    exact ⟨i,j,g,hg,fun a b x => (h1 a (b,x)).trans (congrArg (xor (i&&a)) (h2 b x))⟩
  | tail s ih =>
    obtain ⟨i,pg,hp,h1⟩ := hf
    obtain ⟨j,p,hp,h2⟩ := hp
    obtain ⟨u,v,g,hg,H⟩ := ih p hp
    refine ⟨u,v,_,triple_aff i j g hg,?_⟩
    intro a b x
    obtain ⟨c,d,x⟩ := x
    change f (c,d,insert s a b x) = _
    rw [h1,h2,H]
    simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]

theorem scale_aff {n} (u : Bool) (f : Cube n → Bool) (hf : Aff n f) : Aff n (fun x => u && f x) := by
  cases u
  · exact (affClosed n).nil
  · simpa using hf

theorem insert_pull {m} (s : Site m) (a b : RawX m → Bool) (ha : Aff _ a) (hb : Aff _ b)
    (f : RawX (m+1) → Bool) (hf : Aff _ f) : Aff _ (fun x => f (insert s (a x) (b x) x)) := by
  obtain ⟨u,v,g,hg,H⟩ := insert_aff_coeff s f hf
  have e : (fun x => f (insert s (a x) (b x) x)) =
    bx (fun x => u && a x) (bx (fun x => v && b x) g) := funext (fun x => H _ _ x)
  rw [e]
  exact (affClosed _).xor (scale_aff _ _ ha) ((affClosed _).xor (scale_aff _ _ hb) hg)

theorem skip_two {n} (f : Cube n → Bool) (hf : Aff n f) :
    Aff (n+2) (fun x => f x.2.2) := ⟨false,fun x => f x.2,⟨false,f,hf,by simp⟩,by simp⟩

/-- Every homogeneous raw hyperplane admits this affine embedding of m
surviving pairs. The sacrificed pair has product zero identically. -/
theorem pivot {m} (f : RawX (m+1) → Bool) (hf : Aff _ f) (h₀ : f (origin _)=false) :
    ∃ s : Site m, ∃ a b : RawX m → Bool, Aff _ a ∧ Aff _ b ∧
       (∀x, (a x && b x)=false) ∧ ∀x, f (insert s (a x) (b x) x)=false := by
  obtain ⟨i,p,hp,h1⟩ := hf
  obtain ⟨j,g,hg,h2⟩ := hp
  have hs (a b : Bool) (x : RawX m) : f (a,b,x)=xor (i&&a) (xor (j&&b) (g x)) := by rw [h1,h2]
  cases i
  case true =>
    refine ⟨.head m,g,zero,hg,(affClosed _).nil,fun x => by simp [zero],?_⟩
    intro x; change f (_,_,x)=false; rw [hs]; simp [zero]
  case false =>
    cases j
    case true =>
      refine ⟨.head m,zero,g,(affClosed _).nil,hg,fun x => by simp [zero],?_⟩
      intro x; change f (_,_,x)=false; rw [hs]; simp [zero]
    case false =>
      have gz : g (origin _)=false := by
        change f (false,false,origin _)=false at h₀
        rw [hs] at h₀
        simpa using h₀
      cases m with
      | zero =>
        refine ⟨.head 0,zero,zero,(affClosed _).nil,(affClosed _).nil,fun _ => rfl,?_⟩
        intro x; cases x; exact h₀
      | succ n =>
        obtain ⟨s,a,b,ha,hb,ab,G⟩ := pivot g hg gz
        refine ⟨.tail s,fun x => a x.2.2,fun x => b x.2.2,skip_two a ha,skip_two b hb,fun x => ab x.2.2,?_⟩
        intro x; obtain ⟨c,d,y⟩ := x
        change f (c,d,insert s (a y) (b y) y)=false
        rw [hs,G]; simp
termination_by m

#print axioms pivot
end C03.Pivot
