import Collision
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace C03.Decoder
open C03.Collision

/-- Homogeneous raw forms and their actual evaluations on the raw domain. -/
structure Raw (X R : Type) where
  z : R
  add : R → R → R
  ev : R → X → Bool
  zero_eval : ∀ x, ev z x = false
  add_eval : ∀ a b x, ev (add a b) x = xor (ev a x) (ev b x)

abbrev Wire (R : Type) := R × V
variable {X R : Type} (S : Raw X R) (C : X → V)

def add (u v : Wire R) : Wire R := (S.add u.1 v.1, u.2 ^^^ v.2)
def ev (u : Wire R) (x : X) : Bool := xor (S.ev u.1 x) (dot u.2 (C x))

theorem add_ev (u v : Wire R) (x : X) :
    ev S C (add S u v) x = xor (ev S C u x) (ev S C v x) := by
  simp only [ev, add, S.add_eval, dot_xor]
  cases S.ev u.1 x <;> cases S.ev v.1 x <;> cases dot u.2 (C x) <;> cases dot v.2 (C x) <;> rfl

theorem zero_cache (u : Wire R) (hu : u.2=0) (x : X) : ev S C u x = S.ev u.1 x := by
  simp [ev,hu,dot]

theorem cancel (u v : Wire R) (h : u.2=v.2) (x : X) :
    xor (ev S C u x) (ev S C v x) = S.ev (S.add u.1 v.1) x := by
  simp only [ev,h,S.add_eval]
  cases S.ev u.1 x <;> cases S.ev v.1 x <;> cases dot v.2 (C x) <;> rfl

inductive Mode where | dep | indep
deriving DecidableEq
def op : Mode → Bool → Bool → Bool
  | .dep => Bool.and
  | .indep => Bool.or
def coord (u v : Wire R) : Mode → Prop
  | .dep => u.2=0
  | .indep => ind u.2 v.2 = true

structure Gate (q : X → Bool) where
  u : Wire R
  v : Wire R
  d : Wire R
  m : Mode
  good : coord u v m
  runs : ∀x, q x = xor (op m (ev S C u x) (ev S C v x)) (ev S C d x)

/-- The input here is a genuine one-AND equation in lifted homogeneous
affine forms. Operand constants are discharged by the next finite identity. -/
theorem normalize (q : X → Bool) (u v d : Wire R)
    (h : ∀ x, q x = xor ((ev S C u x) && (ev S C v x)) (ev S C d x)) :
    Nonempty (Gate S C q) := by
  by_cases h0 : u.2=0
  · exact ⟨⟨u,v,d,.dep,h0,h⟩⟩
  by_cases h1 : v.2=0
  · exact ⟨⟨v,u,d,.dep,h1,fun x => by rw [h]; simp [op,Bool.and_comm]⟩⟩
  by_cases he : u.2=v.2
  · refine ⟨⟨add S u v,v,add S d v,.dep,?_,?_⟩⟩
    · simp [coord,add,he]
    · intro x
      rw [h,add_ev,add_ev]
      cases ev S C u x <;> cases ev S C v x <;> cases ev S C d x <;> rfl
  · refine ⟨⟨u,v,add S (add S d u) v,.indep,?_,?_⟩⟩
    · simpa [coord,ind,he] using And.intro h0 h1
    · intro x
      rw [h,add_ev,add_ev]
      cases ev S C u x <;> cases ev S C v x <;> cases ev S C d x <;> rfl

theorem offset_identity : ∀ u v d a b : Bool,
  xor ((xor u a) && (xor v b)) d =
    xor (u && v) (xor (xor d (a && b)) (xor (a && v) (b && u))) := by decide

def inside (a b x : V) : Bool := (x == a) || (x == b) || (x == (a ^^^ b))
def common (a b c d : V) := if inside c d a then a else if inside c d b then b else a ^^^ b
def preliminary (a b x : V) := if a=x then b else a
def second (a b x : V) := if preliminary a b x ≤ ((preliminary a b x) ^^^ x) then preliminary a b x else ((preliminary a b x) ^^^ x)

set_option maxHeartbeats 2000000 in
theorem common_spec : ∀ a b c d : V, ind a b → ind c d →
   let t := common a b c d
   inside a b t ∧ inside c d t ∧
    (second a b t = second c d t ∨ ind t ((second a b t) ^^^ (second c d t))) := by decide

def firstWire (u v : Wire R) (t : V) := if u.2=t then u else if v.2=t then v else add S u v
def preliminaryWire (u v : Wire R) (t : V) := if u.2=t then v else u
def nextWire (u v : Wire R) (t : V) :=
  if preliminary u.2 v.2 t ≤ ((preliminary u.2 v.2 t) ^^^ t)
  then preliminaryWire u v t else add S (preliminaryWire u v t) (firstWire S u v t)

theorem first_coeff (u v : Wire R) (t : V) (ht : inside u.2 v.2 t) :
    (firstWire S u v t).2=t := by
  unfold firstWire
  split
  next h => exact h
  split
  next h => exact h
  next ha hb =>
    simp only [inside,Bool.or_eq_true,beq_iff_eq] at ht
    rcases ht with (h|h)|h
    · exact False.elim (ha h.symm)
    · exact False.elim (hb h.symm)
    · exact h.symm

theorem pre_coeff (u v : Wire R) (t : V) :
    (preliminaryWire u v t).2=preliminary u.2 v.2 t := by
  simp [preliminaryWire,preliminary]; split <;> rfl

theorem next_coeff (u v : Wire R) (t : V) (ht : inside u.2 v.2 t) :
    (nextWire S u v t).2=second u.2 v.2 t := by
  unfold nextWire second
  split
  next _ => exact pre_coeff _ _ _
  next _ => simp [add,pre_coeff,first_coeff S _ _ _ ht]

theorem or_preorder (u v : Wire R) (t : V) (x : X) :
    (ev S C u x || ev S C v x) =
    (ev S C (firstWire S u v t) x || ev S C (preliminaryWire u v t) x) := by
  unfold firstWire preliminaryWire
  split
  · rfl
  · split
    · exact Bool.or_comm _ _
    · rw [add_ev]
      cases ev S C u x <;> cases ev S C v x <;> rfl

theorem or_order (u v : Wire R) (t : V) (x : X) :
    (ev S C u x || ev S C v x) =
    (ev S C (firstWire S u v t) x || ev S C (nextWire S u v t) x) := by
  rw [or_preorder S C u v t x]
  unfold nextWire
  split
  · rfl
  · rw [add_ev]
    cases ev S C (firstWire S u v t) x <;> cases ev S C (preliminaryWire u v t) x <;> rfl

/-- The two interfaces use homogeneous hyperplanes through the anchor.
The second is precisely the geometric conclusion obtained by eliminating
two known linearly independent cache parities on the relevant quadric level. -/
def FlatBlock (q : X → Bool) :=
  ∀ a b d : R, ¬ ∀ x, S.ev a x=false → S.ev b x=false → q x = S.ev d x
def LevelBlock (q : X → Bool) (h : R) :=
  ∀ (d : R) (β e f : Bool) (u v : Wire R), ind u.2 v.2 →
   ¬ ∀x, S.ev h x=false → xor (q x) (S.ev d x)=β →
      ev S C u x=e ∧ ev S C v x=f

theorem xor_tag (q r : X → Bool) (g : Gate S C q) (j : Gate S C r)
    (same : g.d.2 = j.d.2) (x : X) :
    xor (xor (q x) (r x)) (S.ev (S.add g.d.1 j.d.1) x) =
      xor (op g.m (ev S C g.u x) (ev S C g.v x)) (op j.m (ev S C j.u x) (ev S C j.v x)) := by
  rw [g.runs,j.runs,←cancel S C g.d j.d same x]
  cases op g.m (ev S C g.u x) (ev S C g.v x) <;> cases op j.m (ev S C j.u x) (ev S C j.v x) <;>
    cases ev S C g.d x <;> cases ev S C j.d x <;> rfl

theorem dep_zero (q : X → Bool) (g : Gate S C q) (hm : g.m=.dep) (h : g.d.2=0)
    (blocked : ∀ a d : R, ¬∀x, S.ev a x=false → q x=S.ev d x) : False := by
  have hu := g.good
  rw [hm] at hu
  apply blocked g.u.1 g.d.1
  intro x ha
  rw [g.runs,hm,zero_cache S C g.u hu,zero_cache S C g.d h,ha]
  simp [op]

theorem indep_zero (q : X → Bool) (g : Gate S C q) (hm : g.m=.indep) (h : g.d.2=0)
    (blocked : LevelBlock S C q S.z) : False := by
  have hu := g.good
  rw [hm] at hu
  apply blocked g.d.1 false false false g.u g.v hu
  intro x _ hx
  apply address_level
  rw [g.runs,hm,zero_cache S C g.d h] at hx
  simpa [op] using hx

theorem bool_agree : ∀ u v : Bool, xor u v = false → u = v := by decide

theorem eq_on (u v : Wire R) (same : u.2=v.2) (x : X)
    (h : S.ev (S.add u.1 v.1) x=false) : ev S C u x = ev S C v x := by
  have hh := cancel S C u v same x
  rw [h] at hh
  exact bool_agree _ _ hh

theorem dep_dep (q r : X → Bool) (g : Gate S C q) (j : Gate S C r)
    (same : g.d.2=j.d.2) (m : g.m=.dep) (n : j.m=.dep)
    (flat : FlatBlock S (fun x => xor (q x) (r x))) : False := by
  have gm := g.good
  have jm := j.good
  rw [m] at gm
  rw [n] at jm
  apply flat g.u.1 j.u.1 (S.add g.d.1 j.d.1)
  intro x hx hy
  have h := xor_tag S C q r g j same x
  rw [m,n,zero_cache S C g.u gm,zero_cache S C j.u jm,hx,hy] at h
  exact bool_agree _ _ h

theorem dep_indep (q r : X → Bool) (g : Gate S C q) (j : Gate S C r)
    (same : g.d.2=j.d.2) (m : g.m=.dep) (n : j.m=.indep)
    (quad : ∀ h, LevelBlock S C (fun x => xor (q x) (r x)) h) : False := by
  have gm := g.good
  have jm := j.good
  rw [m] at gm
  rw [n] at jm
  apply quad g.u.1 (S.add g.d.1 j.d.1) false false false j.u j.v jm
  intro x hx hy
  have h := xor_tag S C q r g j same x
  rw [m,n,zero_cache S C g.u gm,hx] at h
  apply address_level
  simpa [op] using h.symm.trans hy

theorem ind_ind (q r : X → Bool) (g : Gate S C q) (j : Gate S C r)
    (same : g.d.2=j.d.2) (m : g.m=.indep) (n : j.m=.indep)
    (flat : FlatBlock S (fun x => xor (q x) (r x)))
    (quad : ∀ h, LevelBlock S C (fun x => xor (q x) (r x)) h) : False := by
  have gm := g.good
  have jm := j.good
  rw [m] at gm
  rw [n] at jm
  let t := common g.u.2 g.v.2 j.u.2 j.v.2
  let a := firstWire S g.u g.v t
  let b := nextWire S g.u g.v t
  let c := firstWire S j.u j.v t
  let d := nextWire S j.u j.v t
  obtain ⟨hg,hj,rest⟩ := common_spec _ _ _ _ gm jm
  have atc : a.2=t := first_coeff S _ _ _ hg
  have ctc : c.2=t := first_coeff S _ _ _ hj
  have first_same := atc.trans ctc.symm
  have shifted (x : X) : xor (xor (q x) (r x)) (S.ev (S.add g.d.1 j.d.1) x) =
      xor (ev S C a x || ev S C b x) (ev S C c x || ev S C d x) := by
    have hh := xor_tag S C q r g j same x
    rw [m,n] at hh
    simp only [op] at hh
    rw [or_order S C g.u g.v t x,or_order S C j.u j.v t x] at hh
    exact hh
  rcases rest with eq|ne
  · have e : b.2=d.2 := (next_coeff S g.u g.v t hg).trans (eq.trans (next_coeff S j.u j.v t hj).symm)
    apply flat (S.add a.1 c.1) (S.add b.1 d.1) (S.add g.d.1 j.d.1)
    intro x hx hy
    have hh := shifted x
    rw [eq_on S C a c first_same x hx,eq_on S C b d e x hy] at hh
    apply bool_agree
    simpa only [Bool.xor_self] using hh
  · have e : ind a.2 (add S b d).2 := by
      change ind a.2 (b.2 ^^^ d.2) = true
      rw [atc,next_coeff S g.u g.v t hg,next_coeff S j.u j.v t hj]
      exact ne
    apply quad (S.add a.1 c.1) (S.add g.d.1 j.d.1) true false true a (add S b d) e
    intro x hx hy
    have hh := shifted x
    rw [←eq_on S C a c first_same x hx] at hh
    have h' := common_operand_level _ _ _ (hh.symm.trans hy)
    exact ⟨h'.1, (add_ev S C b d x).trans h'.2⟩

/-- The raw flat and quadratic-level interfaces prohibit any encoding
with one lifted multiplication for each of eight incompatible queries. -/
theorem eight_gate_obstruction (q : Fin 8 → X → Bool)
    (gates : ∀ i, ∃ a b d : Wire R, ∀x, q i x =
        xor ((ev S C a x) && (ev S C b x)) (ev S C d x))
    (one : ∀ i a d, ¬∀x, S.ev a x=false → q i x = S.ev d x)
    (individual : ∀ i, LevelBlock S C (q i) S.z)
    (flat : ∀ i j, i≠j → FlatBlock S (fun x => xor (q i x) (q j x)))
    (quad : ∀ i j, i≠j → ∀ h, LevelBlock S C (fun x => xor (q i x) (q j x)) h) :
    False := by
  classical
  have ng : ∀ i, Nonempty (Gate S C (q i)) := by
    intro i
    obtain ⟨a,b,d,H⟩ := gates i
    exact normalize S C _ a b d H
  let g := fun i => (ng i).some
  let label : Fin 8 → V := fun i => (g i).d.2
  have inj : Function.Injective label := by
    intro i j eqn
    by_contra dif
    cases e : (g i).m <;> cases f : (g j).m
    · exact dep_dep S C _ _ (g i) (g j) eqn e f (flat i j dif)
    · exact dep_indep S C _ _ (g i) (g j) eqn e f (quad i j dif)
    · exact dep_indep S C _ _ (g j) (g i) eqn.symm f e (quad j i (Ne.symm dif))
    · exact ind_ind S C _ _ (g i) (g j) eqn e f (flat i j dif) (quad i j dif)
  let FL : Fin 8 → Fin 8 := fun i => (label i).toFin
  have aux : Function.Injective FL := fun _ _ e => inj (BitVec.eq_of_toFin_eq e)
  obtain ⟨i,H⟩ := (Finite.injective_iff_surjective.mp aux) 0
  have hz : (g i).d.2=0 := BitVec.eq_of_toFin_eq H
  cases m : (g i).m
  · exact dep_zero S C _ (g i) m hz (one i)
  · exact indep_zero S C _ (g i) m hz (individual i)

#print axioms eight_gate_obstruction
end C03.Decoder
