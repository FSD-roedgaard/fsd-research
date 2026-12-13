import Eliminate
import Mathlib.Data.ZMod.Basic

/- Boolean polynomials relative to a set of available wire functions.
   A new AND raises the permitted polynomial degree by at most one,
   even with arbitrary fan-out and cancellation. -/
namespace C07Poly
open C07Elim Finset
open scoped Classical
variable {X ι : Type}

inductive Poly (V : Wire X → Prop) : ℕ → Wire X → Prop
  | const (d : ℕ) (b : Bool) : Poly V d (fun _ => b)
  | add {d f g} : Poly V d f → Poly V d g → Poly V d (bx f g)
  | up {d f} : Poly V d f → Poly V (d+1) f
  | times {d f a} : V a → Poly V d f → Poly V (d+1) (ba a f)

theorem atom {V : Wire X → Prop} {a} (h : V a) : Poly V 1 a := by
  have t := Poly.times h (Poly.const 0 true)
  have e : ba a (fun _ => true) = a := by funext x; simp [ba]
  rw [e] at t
  exact t

theorem pull {V : Wire X → Prop} {a b d f} (ha : V a) (hb : V b)
    (p : Poly (adjoin V (ba a b)) d f) :
    Poly V (d+1) f ∧ Poly V (d+2) (ba (ba a b) f) := by
  induction p with
  | const d c =>
      exact ⟨.const _ _,by
        have e : ba (ba a b) (fun _ => c) = ba a (ba b (fun _ => c)) := by
          funext x; simp [ba,Bool.and_assoc]
        rw [e]
        exact .times ha (.times hb (.const d c))⟩
  | add h₁ h₂ i j =>
      refine ⟨.add i.1 j.1, ?_⟩
      have distributive (u v w : Wire X) :
          ba w (bx u v) = bx (ba w u) (ba w v) := by
        funext x; simp only [ba,bx]; cases w x <;> simp
      rw [distributive]
      exact .add i.2 j.2
  | up h i => exact ⟨.up i.1, .up i.2⟩
  | @times d f v hv _ ih =>
      have swap (g : Wire X) :
          ba (ba a b) (ba g f) = ba g (ba (ba a b) f) := by
        funext x; simp only [ba]; rw [Bool.and_left_comm]
      rcases hv with hv | ⟨g,hg,rfl⟩
      · rw [swap]; exact ⟨.times hv ih.1,.times hv ih.2⟩
      · have e : ba (bx g (ba a b)) f =
            bx (ba g f) (ba (ba a b) f) := by
          funext x; simp only [bx,ba]; cases f x <;> simp
        have e' : ba (ba a b) (bx (ba g f) (ba (ba a b) f)) =
            bx (ba g (ba (ba a b) f)) (ba (ba a b) f) := by
          funext x
          simp only [ba,bx]
          cases a x <;> cases b x <;> cases g x <;> cases f x <;> rfl
        rw [e,e']
        exact ⟨.add (.times hg ih.1) ih.2, .add (.times hg ih.2) (.up ih.2)⟩

theorem reverse_run {V W : Wire X → Prop} {t d : ℕ} {f}
    (r : Run V t W) (h : Poly W d f) : Poly V (d+t) f := by
  induction r generalizing d with
  | nil => exact h
  | next ha hb _ ih =>
    rw [←Nat.add_assoc]
    exact (pull ha hb (ih h)).1

inductive Aff (ι : Type) : Wire (Wire ι) → Prop
  | const (b : Bool) : Aff ι (fun _ => b)
  | var (j : ι) : Aff ι (fun x => x j)
  | add {f g} : Aff ι f → Aff ι g → Aff ι (bx f g)

theorem base_closed : Closed (Aff ι) := ⟨.const false,fun a b => Aff.add a b⟩

theorem preserve {V W : Wire X → Prop} {t a}
    (r : Run V t W) (h : V a) : W a := by
  induction r with
  | nil => exact h
  | next _ _ _ ih => exact ih (Or.inl h)

theorem absorb [Fintype ι] {W t} {h : Wire (Wire ι)} {H : Wire ι → Wire ι}
    (r : Run (Aff ι) t W) (coords : Coords W H)
    (endwire : W (fun x => h x ^^ dot x (H x))) : Poly (Aff ι) (2+t) h := by
  apply reverse_run r
  have aux (l : List ι) : Poly W 2 (fun x =>
      l.foldr (fun i a => ((x i && H x i) ^^ a)) false) := by
    induction l with
    | nil => exact .const 2 false
    | cons i l ih =>
      exact .add (.times (preserve r (.var i)) (atom (coords i))) ih
  have e : h = bx (fun x => h x ^^ dot x (H x)) (fun x => dot x (H x)) := by
    funext x; simp [bx,Bool.xor_assoc]
  exact e.symm ▸ (Poly.add (Poly.up (atom endwire)) (aux univ.toList) :
    Poly W 2 (bx (fun x => h x ^^ dot x (H x)) (fun x => dot x (H x))))

#print axioms reverse_run
#print axioms absorb
end C07Poly
