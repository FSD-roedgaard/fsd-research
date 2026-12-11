import Lift
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
/-! Eight specified distance-three, weight-at-least-two masks cannot
    all have a one-gate normal form with a raw affine first operand. -/
namespace C02Slice
open C01 C01Lift
abbrev X := Cube 12
abbrev W := Wire X
def selected (i : Fin 8) : Nat := ([11,12,18,21,33,38,56,63] : List Nat)[i.val]!
def mask (s : Nat) : Cube 6 :=
  (s.testBit 0,s.testBit 1,s.testBit 2,s.testBit 3,s.testBit 4,s.testBit 5,())
def query (i : Fin 8) := pairQ 6 (mask (selected i))
theorem heavy : ∀ i : Fin 8, 1 < active 6 (mask (selected i)) := by decide
theorem far : ∀ i j : Fin 8, i ≠ j →
    2 < active 6 (addMask 6 (mask (selected i)) (mask (selected j))) := by decide

structure Leaf (P : Fin 8 → W) (x0 : X) (q : W) (tag : Fin 8) : Type where
  t : W
  a : W
  ta : Aff 12 t
  aa : Aff 12 a
  eqn : ∀ x, t x = t x0 → q x = (a x ^^ P tag x)

theorem distinctTags {P x0} {i j : Fin 8} (diff : i ≠ j) {tag : Fin 8}
    (a : Leaf P x0 (query i) tag) (b : Leaf P x0 (query j) tag) : False := by
  have hard : NoFlat 2 (bx (query i) (query j)) := by
    unfold query
    rw [pair_xor]
    exact pairNoFlat 6 _ 2 (far i j diff)
  apply hard x0 [a.t,b.t] (by simp) (by
    intro t ht
    rcases List.mem_cons.mp ht with h|h
    · exact h ▸ a.ta
    · exact List.mem_singleton.mp h ▸ b.ta)
    (bx a.a b.a) ((affClosed 12).xor a.aa b.aa)
  intro x hx
  change (query i x ^^ query j x) = (a.a x ^^ b.a x)
  rw [a.eqn x (cellHead hx),b.eqn x (cellHead (cellTail hx))]
  cases a.a x <;> cases b.a x <;> cases P tag x <;> rfl

theorem zeroExcluded {P x0} (hp : P 0 = zero) (i : Fin 8)
    (L : Leaf P x0 (query i) 0) : False := by
  have hard := pairNoFlat 6 _ 1 (heavy i)
  apply hard x0 [L.t] (by simp) (by
    intro t ht
    exact List.mem_singleton.mp ht ▸ L.ta) L.a L.aa
  intro x hx
  simpa [hp,zero,query] using L.eqn x (cellHead hx)

theorem eightObstruction {P x0} (hp : P 0 = zero)
    (all : ∀ i : Fin 8, ∃ tag, Nonempty (Leaf P x0 (query i) tag)) : False := by
  classical
  choose label h using all
  have inj : Function.Injective label := by
    intro i j eqn
    by_contra diff
    obtain ⟨L⟩ := h i
    obtain ⟨M⟩ := h j
    exact distinctTags diff L (eqn.symm ▸ M)
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp inj) 0
  exact zeroExcluded hp i (hi ▸ (h i).some)

structure RawOperand (P : Fin 8 → W) (q : W) : Type where
  a : W
  b : W
  d : W
  u : Fin 8
  w : Fin 8
  ha : Aff 12 a
  hb : Aff 12 b
  hd : Aff 12 d
  gate : ∀x, q x = ((a x && (b x ^^ P u x)) ^^ (d x ^^ P w x))

theorem leaf_of_raw {P : Fin 8 → W} (cl : ∀ i j, ∃ k, bx (P i) (P j) = P k)
    (x0 : X) {q : W} (r : RawOperand P q) : ∃ tag, Nonempty (Leaf P x0 q tag) := by
  cases e : r.a x0 with
  | false =>
    refine ⟨r.w, ⟨r.a,r.d,r.ha,r.hd,?_⟩⟩
    intro x hx
    rw [r.gate,hx,e]
    simp
  | true =>
    obtain ⟨k,hk⟩ := cl r.u r.w
    refine ⟨k,⟨r.a,bx r.b r.d,r.ha,(affClosed 12).xor r.hb r.hd,?_⟩⟩
    intro x hx
    rw [r.gate,hx,e,← hk]
    simp only [Bool.true_and,bx]
    cases r.b x <;> cases r.d x <;> cases P r.u x <;> cases P r.w x <;> rfl

theorem no_all_raw_operand (P : Fin 8 → W) (hp : P 0 = zero)
    (cl : ∀ i j, ∃ k, bx (P i) (P j) = P k)
    (dec : ∀ i, Nonempty (RawOperand P (query i))) : False := by
  apply eightObstruction (x0 := origin 12) hp
  intro i
  exact leaf_of_raw cl (origin 12) (dec i).some

#print axioms no_all_raw_operand
end C02Slice

namespace C02Slice
/-- A four-variable restriction of a normalized slice. Bit 4 stores the
    constant, bits 0,...,3 store the raw affine coefficients. -/
def raw4 (a : Fin 32) (x : Fin 16) : Bool :=
  a.val.testBit 4 ^^ ((a.val.testBit 0) && (x.val.testBit 0)) ^^
    ((a.val.testBit 1) && (x.val.testBit 1)) ^^
    ((a.val.testBit 2) && (x.val.testBit 2)) ^^
    ((a.val.testBit 3) && (x.val.testBit 3))
def diag4 (u : Fin 4) (x : Fin 16) : Bool :=
  ((u.val.testBit 0) && (x.val.testBit 0) && (x.val.testBit 1)) ^^
  ((u.val.testBit 1) && (x.val.testBit 2) && (x.val.testBit 3))
def det2 (u v : Fin 4) :=
  ((u.val.testBit 0) && (v.val.testBit 1)) ^^
  ((u.val.testBit 1) && (v.val.testBit 0))
def sumAt (f : Fin 16 → Bool) : List (Fin 16) → Bool
  | [] => false
  | i::is => f i ^^ sumAt f is
def sum4 (f : Fin 16 → Bool) := sumAt f (List.finRange 16)
theorem sum_xor (f g : Fin 16 → Bool) :
    sum4 (fun x => f x ^^ g x) = (sum4 f ^^ sum4 g) := by
  unfold sum4
  generalize List.finRange 16 = L
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [sumAt,ih]
    cases f j <;> cases g j <;> cases sumAt f L <;> cases sumAt g L <;> rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem raw_raw : ∀ a b : Fin 32, sum4 (fun x => raw4 a x && raw4 b x) = false := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem raw_diag : ∀ (a : Fin 32) (u : Fin 4), sum4 (fun x => raw4 a x && diag4 u x) = false := by decide
theorem raw_vanish : ∀ a : Fin 32, sum4 (raw4 a) = false := by decide
theorem diag_vanish : ∀ u : Fin 4, sum4 (diag4 u) = false := by decide
theorem quartic : ∀ u v : Fin 4, sum4 (fun x => diag4 u x && diag4 v x) = det2 u v := by decide

def gate4 (a b d : Fin 32) (u v w : Fin 4) (x : Fin 16) :=
  ((raw4 a x ^^ diag4 u x) && (raw4 b x ^^ diag4 v x)) ^^
    (raw4 d x ^^ diag4 w x)
theorem expand_gate (a b d : Fin 32) (u v w : Fin 4) :
    gate4 a b d u v w = fun x =>
        ((raw4 a x && raw4 b x) ^^ (raw4 a x && diag4 v x)) ^^
        ((raw4 b x && diag4 u x) ^^ (diag4 u x && diag4 v x)) ^^
        (raw4 d x ^^ diag4 w x) := by
  funext x
  unfold gate4
  cases raw4 a x <;> cases raw4 b x <;> cases raw4 d x <;>
    cases diag4 u x <;> cases diag4 v x <;> cases diag4 w x <;> rfl
theorem gate_minor_zero (a b d : Fin 32) (u v w s : Fin 4)
    (h : gate4 a b d u v w = diag4 s) : det2 u v = false := by
  have hz := congrArg sum4 h
  rw [expand_gate] at hz
  simp only [sum_xor,raw_raw,raw_diag,raw_vanish,diag_vanish,quartic] at hz
  simpa using hz

def project (u : Fin 8) (i j : Fin 3) : Fin 4 :=
  ⟨(u.val.testBit i.val).toNat + 2*(u.val.testBit j.val).toNat, by
    cases u.val.testBit i.val <;> cases u.val.testBit j.val <;> decide⟩
theorem minors (u v : Fin 8)
    (h : ∀ i j : Fin 3, i ≠ j → det2 (project u i j) (project v i j) = false) :
    u = 0 ∨ v = 0 ∨ u = v := by
  have hh : ∀ a b : Fin 8,
      (∀ i j : Fin 3, i ≠ j → det2 (project a i j) (project b i j) = false) →
        a=0 ∨ b=0 ∨ a=b := by decide
  exact hh u v h

/-- Independently of all values outside the six-raw-bit slice, if the
    remaining cache coordinates are precisely its three products, the
    quadratic cache coefficient minor vanishes for every pair of positions. -/
theorem dependent_on_normalized_slice (u v : Fin 8)
    (trace : ∀ i j : Fin 3, i ≠ j →
      ∃ (a b d : Fin 32) (w s : Fin 4),
       gate4 a b d (project u i j) (project v i j) w = diag4 s) :
    u=0 ∨ v=0 ∨ u=v := by
  apply minors u v
  intro i j hij
  obtain ⟨a,b,d,w,s,eqn⟩ := trace i j hij
  exact gate_minor_zero a b d _ _ w s eqn

#print axioms dependent_on_normalized_slice
end C02Slice

namespace C02Slice
open C01 C01Lift
structure Gate (P : Fin 8 → W) (q : W) : Type where
  a : W
  b : W
  d : W
  u : Fin 8
  v : Fin 8
  w : Fin 8
  ha : Aff 12 a
  hb : Aff 12 b
  hd : Aff 12 d
  gate : ∀x, q x = (((a x ^^ P u x) && (b x ^^ P v x)) ^^ (d x ^^ P w x))

theorem raw_of_dependent {P : Fin 8 → W} (hp : P 0 = zero)
    (cl : ∀ i j, ∃ k, bx (P i) (P j) = P k)
    {q : W} (s : Gate P q) (dep : s.u=0 ∨ s.v=0 ∨ s.u=s.v) :
    Nonempty (RawOperand P q) := by
  rcases dep with h|h|h
  · refine ⟨s.a,s.b,s.d,s.v,s.w,s.ha,s.hb,s.hd,?_⟩
    intro x
    simpa [h,hp,zero] using s.gate x
  · refine ⟨s.b,s.a,s.d,s.u,s.w,s.hb,s.ha,s.hd,?_⟩
    intro x
    simpa [h,hp,zero,Bool.and_comm] using s.gate x
  · obtain ⟨k,hk⟩ := cl s.w s.v
    refine ⟨bx s.a s.b,s.b,bx s.d s.b,s.v,k,(affClosed 12).xor s.ha s.hb,s.hb,
      (affClosed 12).xor s.hd s.hb,?_⟩
    intro x
    rw [s.gate,h,← hk]
    simp only [bx]
    cases s.a x <;> cases s.b x <;> cases s.d x <;> cases P s.v x <;> cases P s.w x <;> rfl

/-- The hypothesis 'trace' records the actual four-variable restrictions
of each chosen gate on an affine-product slice, in normalized coordinates.
This theorem checks both the quartic obstruction on that slice and its
incompatibility with the full six-pair decoders. -/
theorem normalized_slice_obstruction (P : Fin 8 → W) (hp : P 0 = zero)
    (cl : ∀ i j, ∃ k, bx (P i) (P j) = P k)
    (G : ∀ t, Gate P (query t))
    (trace : ∀ t (i j : Fin 3), i ≠ j →
      ∃ (a b d : Fin 32) (w s : Fin 4),
        gate4 a b d (project (G t).u i j) (project (G t).v i j) w = diag4 s) : False := by
  apply no_all_raw_operand P hp cl
  intro t
  exact raw_of_dependent hp cl (G t) (dependent_on_normalized_slice _ _ (trace t))

#print axioms normalized_slice_obstruction
end C02Slice
