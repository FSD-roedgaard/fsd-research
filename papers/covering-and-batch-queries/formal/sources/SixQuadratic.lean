import QuadraticElimination

namespace C02SixQuadratic
open C01 C01Lift C02Quadratic

theorem pairQuadratic (m) (s : Cube m) : Quadratic (pairN m) (pairQ m s) := by
  induction m with
  | zero => exact quad_aff (affClosed _).nil
  | succ m ih =>
    obtain ⟨b,t⟩ := s
    intro d
    obtain ⟨u,v,d⟩ := d
    let G := dif d (pairQ m t)
    let H := bx (fun _ => b && u && v) G
    have hh : Aff _ H := (affClosed _).xor (aff_const _ _) (ih t d)
    let J : Wire (Cube (pairN m+1)) := fun y => ((b && u) && y.1) ^^ H y.2
    have hj : Aff _ J := ⟨b && u,H,hh,by intros; rfl⟩
    refine ⟨b && v,J,hj,?_⟩
    rintro h ⟨j,x⟩
    simp only [dif,shift,addMask,pairQ,J,H,G,bx]
    change (((b && h && j) ^^ pairQ m t x) ^^ ((b && (h ^^ u) && (j ^^ v)) ^^ pairQ m t (addMask (pairN m) x d))) = _
    cases b <;> cases t1 : pairQ m t x <;> cases t2 : pairQ m t (addMask (pairN m) x d) <;>
      cases h <;> cases j <;> cases u <;> cases v <;> rfl

def near (s u : Cube 6) : Int := if hamming 6 s u ≤ 1 then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem seven (u : Cube 6) : total 6 (fun s => near s u) = 7 := by
  obtain ⟨a,b,c,d,e,f,z⟩ := u
  cases z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem tmono {n} {f g : Cube n → Int} (h : ∀ x, f x ≤ g x) : total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact add_le_add (ih fun x => h (false,x)) (ih fun x => h (true,x))
theorem tnonneg {n} {f : Cube n → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ total n f := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact add_nonneg (ih fun x => h (false,x)) (ih fun x => h (true,x))
theorem atmostTotal {n} {f : Cube n → Int} (h : ∀ x, 0 ≤ f x) (x : Cube n) :
    f x ≤ total n f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have p := tnonneg (fun y => h (false,y))
    have q := tnonneg (fun y => h (true,y))
    cases b with
    | false => exact (ih (fun y => h (false,y)) x).trans (le_add_of_nonneg_right q)
    | true => exact (ih (fun y => h (true,y)) x).trans (le_add_of_nonneg_left p)

theorem transpose (m n : Nat) (f : Cube m → Cube n → Int) :
    total m (fun x => total n (f x)) = total n (fun y => total m (fun x => f x y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total m (fun x => total n (f (false,x))) + total m (fun x => total n (f (true,x))) = _
    rw [ih,ih,← total_add]; rfl

theorem no_eight_centers (D : Cube 3 → Cube 6) :
    ¬ ∀ s, ∃ t, hamming 6 s (D t) ≤ 1 := by
  intro h
  have lo (s : Cube 6) : (1:Int) ≤ total 3 (fun t => near s (D t)) := by
    obtain ⟨t,ht⟩ := h s
    have v := atmostTotal (n:=3) (f:=fun t => near s (D t))
      (fun w => by change (0:Int) ≤ if hamming 6 s (D w) ≤ 1 then 1 else 0; split <;> decide) t
    simpa [near,ht] using v
  have g := tmono lo
  rw [transpose 6 3 (fun s t => near s (D t))] at g
  have eqn : (fun t => total 6 (fun s => near s (D t))) = (fun _ => (7:Int)) :=
    funext fun t => seven (D t)
  rw [eqn] at g
  exact (by decide : ¬ (64:Int) ≤ 56) g

/-- An operational exclusion for every list of three arbitrary quadratic cache
    functions of the twelve raw bits. -/
theorem no_three_quadratics (C : List (Wire (Cube (pairN 6)))) (len : C.length=3)
    (hC : ∀ p∈C, Quadratic _ p) :
    ¬ ∀ s, Budget (withCache (Aff _) C) 1 (pairQ 6 s) := by
  intro on
  have cert (t : Cube C.length) := dominatedPair (m:=6) (cacheParity C t)
  choose D hD using cert
  have cover (s : Cube 6) : ∃ t : Cube C.length, hamming 6 s (D t) ≤ 1 := by
    obtain ⟨t,j,hj,r⟩ := (quadratic_elimination C hC _ (pairQuadratic 6 s)).1 (on s)
    rw [bx_comm] at r
    exact ⟨t,(hD t s j r).trans hj⟩
  have no (b : Nat) (h : b=3) (cent : Cube b → Cube 6) :
      ¬ ∀ s, ∃ t, hamming 6 s (cent t) ≤ 1 := by subst b; exact no_eight_centers cent
  exact no C.length len D cover

#print axioms no_three_quadratics
end C02SixQuadratic
