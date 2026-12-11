import ExactModel
namespace C03.Cutoff
open C01 C03.ExactModel C03.SixFromFive

def Feasible (m : Nat) :=
  ∃ p q r : Cube (pairN m) → Bool, ∀ c : Cube m,
    Budget (withCache (Aff (pairN m)) [p,q,r]) 1 (pairQ m c)

def embed0 (m : Nat) (x : Cube (pairN m)) : Cube (pairN (m+1)) := (false,false,x)
theorem aff0 (m : Nat) (f : Cube (pairN (m+1)) → Bool) (hf : Aff _ f) :
    Aff _ (pull (embed0 m) f) := by
  obtain ⟨a,u,⟨b,v,hv,eh⟩,et⟩ := hf
  have e : pull (embed0 m) f = v := by
    funext x
    change f (false,false,x)=v x
    rw [et,eh]; simp
  rwa [e]

theorem signal0 (m : Nat) (ps : List (Cube (pairN (m+1)) → Bool)) (f) (h : withCache (Aff _) ps f) :
    withCache (Aff _) (ps.map (pull (embed0 m))) (pull (embed0 m) f) := by
  induction ps generalizing f with
  | nil => exact aff0 m f h
  | cons p ps ih =>
    rcases h with h|⟨g,h,rfl⟩
    · exact Or.inl (ih f h)
    · exact Or.inr ⟨_,ih g h,rfl⟩

theorem smaller (m : Nat) (h : Feasible (m+1)) : Feasible m := by
  obtain ⟨p,q,r,run⟩ := h
  refine ⟨pull (embed0 m) p,pull (embed0 m) q,pull (embed0 m) r,?_⟩
  intro c
  obtain ⟨j,le,Can⟩ := run (false,c)
  have pulled := canPull Can (embed0 m) (signal0 m [p,q,r])
  have eq : pull (embed0 m) (pairQ (m+1) (false,c)) = pairQ m c := by
    funext x; simp [pull,embed0,pairQ]
  rw [eq] at pulled
  exact ⟨j,le,pulled⟩

theorem monotone {m n} (h : m ≤ n) (ok : Feasible n) : Feasible m := by
  induction h with
  | refl => exact ok
  | @step n _ ih => exact ih (smaller n ok)

def fiveCode : List (Cube 5) := [(true,true,true,false,false,()),(false,false,false,true,false,()),(false,false,false,false,true,())]

theorem cover5 : ∀ a b c d e : Bool, ∃ i : Fin 8,
  active 5 (C01Lift.addMask 5 (center (m:=5) fiveCode i.val) (a,b,c,d,e,())) ≤ 1 := by decide

theorem five_feasible : Feasible 5 := by
  refine ⟨pairQ 5 (true,true,true,false,false,()),
    pairQ 5 (false,false,false,true,false,()),pairQ 5 (false,false,false,false,true,()),?_⟩
  intro c
  obtain ⟨a,b,c,d,e,⟨⟩⟩ := c
  obtain ⟨i,hi⟩ := cover5 a b c d e
  exact compiled (m:=5) fiveCode _ i.val 1 hi

theorem cutoff_from_five (five : FiveLevel) (m : Nat) : Feasible m ↔ m ≤ 5 := by
  constructor
  · intro ok
    by_contra high
    have lower := monotone (m:=6) (by omega : 6 ≤ m) ok
    obtain ⟨p,q,r,all⟩ := lower
    exact (exact_frontier five).1 p q r all
  · exact fun le => monotone le five_feasible

#print axioms cutoff_from_five
end C03.Cutoff
