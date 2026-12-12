/-
12 December 2026. Lean 4.19.0 + Std.

Matrix A is represented through its quadratic kernel x ↦ ⟨x,Ax⟩.
The order is pointwise on all vectors, not entrywise on matrix elements.
A sandwich V* A V acts on the kernel by precomposition with V.
Register vectors are slices in a chosen orthonormal basis. This file
works on pointed spaces. No commutativity of local filters is assumed.
The specialization to Hermitian forms uses linear filters and the
usual interpretation of quadratic forms; these facts, and finding
filters by functional calculus, are external to this proof.
-/
import Std

namespace Rounding.Completion

/-- Head-first decomposition of a finite basis sum. -/
def tot {S : Type} [OfNat S 0] [Add S] : (m : Nat) → (Fin m → S) → S
  | 0, _ => 0
  | m+1, f => f 0 + tot m (fun i => f i.succ)

/-- Elementary ordered scalar laws. share n x means x/(n+1). -/
class Scale (S : Type) [OfNat S 0] [Add S] [Sub S] [LE S] where
  share : Nat → S → S
  scale : ∀ n (x : S), tot (n+1) (fun _ => share n x) = x
  shareMono : ∀ n {x y : S}, x ≤ y → share n x ≤ share n y
  shareAdd : ∀ n (x y : S), share n (x+y) = share n x + share n y
  shareZ : ∀ n, share n 0 = 0
  shareP : ∀ n {x : S}, 0 ≤ x → 0 ≤ share n x
  addA : ∀ x y z : S, x+y+z = x+(y+z)
  addC : ∀ x y : S, x+y = y+x
  addZ : ∀ x : S, x+0 = x
  subZ : (0:S)-0 = 0
  cancel : ∀ {x y : S}, y ≤ x → y+(x-y) = x
  subP : ∀ {x y : S}, y ≤ x → 0 ≤ x-y
  refl : ∀ x : S, x ≤ x
  chain : ∀ {x y z : S}, x ≤ y → y ≤ z → x ≤ z
  mono : ∀ {x y z t : S}, x ≤ y → z ≤ t → x+z ≤ y+t

structure Space where
  V : Type
  z : V

def reg (X : Space) (n : Nat) : Space := ⟨Fin (n+1) → X.V, fun _ => X.z⟩

def ins (X : Space) (n : Nat) (i : Fin (n+1)) (v : X.V) : (reg X n).V :=
  fun j => if j = i then v else X.z

def lift (X : Space) (n : Nat) (K : X.V → X.V) (v : (reg X n).V) :
    (reg X n).V := fun j => K (v j)

def Ker (X : Space) (S : Type) := X.V → S

variable {S : Type} [OfNat S 0] [Add S] [Sub S] [LE S] [Scale S]
open Scale
local instance : Std.Associative (α := S) (·+·) := ⟨addA⟩
local instance : Std.Commutative (α := S) (·+·) := ⟨addC⟩

def Pos (X : Space) (A : Ker X S) : Prop := A X.z = 0 ∧ ∀ v, 0 ≤ A v
def Dom (X : Space) (A B : Ker X S) : Prop := ∀ v, A v ≤ B v
def plus (A B : α → S) : α → S := fun x => A x + B x
def minus (A B : α → S) : α → S := fun x => A x - B x

/-- Partial trace over the most recently appended register. -/
def ptr (X : Space) (n : Nat) (A : Ker (reg X n) S) : Ker X S :=
  fun v => tot (n+1) (fun i => A (ins X n i v))

/-- Tensor a normalized identity onto an operator. -/
def flat (X : Space) (n : Nat) (A : Ker X S) : Ker (reg X n) S :=
  fun v => tot (n+1) (fun i => share n (A (v i)))

/-- Tensor a pure basis state onto an operator. -/
def pure0 (X : Space) (n : Nat) (A : Ker X S) : Ker (reg X n) S :=
  fun v => A (v 0)

theorem zeroA (x : S) : 0+x = x := by rw [addC, addZ]

theorem posAdd {x y : S} (a : 0 ≤ x) (b : 0 ≤ y) : 0 ≤ x+y := by
  have h := mono a b
  rw [addZ] at h
  exact h

theorem totZ (m : Nat) : tot m (fun _ => (0:S)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tot, ih, addZ]

theorem totP {m : Nat} (f : Fin m → S) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ tot m f := by
  induction m with
  | zero => exact refl 0
  | succ m ih => rw [tot]; exact posAdd (hf 0) (ih _ (fun i => hf i.succ))

theorem totLe {n : Nat} {f g : Fin n → S} (h : ∀ i, f i ≤ g i) :
    tot n f ≤ tot n g := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    rw [tot, tot]
    exact mono (h 0) (ih (f := fun i => f i.succ) (g := fun i => g i.succ)
      (fun i => h i.succ))

theorem totPlus (m : Nat) (f g : Fin m → S) :
    tot m (fun i => f i + g i) = tot m f + tot m g := by
  induction m with
  | zero => rw [tot, tot, tot, addZ]
  | succ m ih =>
    rw [tot, tot, tot]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ac_rfl

theorem single (m : Nat) (j : Fin m) (x : S) :
    tot m (fun i => if i = j then x else 0) = x := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => simp only [tot, ↓reduceIte, Fin.succ_ne_zero, totZ, addZ]
    | succ j => simp only [tot, Ne.symm (Fin.succ_ne_zero j), ↓reduceIte, Fin.succ_inj, ih, zeroA]

variable (X : Space) (n : Nat)

theorem insZ (i : Fin (n+1)) : ins X n i X.z = (reg X n).z := by
  funext j
  simp only [ins, ite_self]
  rfl

theorem ptrFlat (A : Ker X S) (h : A X.z = 0) : ptr X n (flat X n A) = A := by
  funext v
  have e (i : Fin (n+1)) : flat X n A (ins X n i v) = share n (A v) := by
    unfold flat
    refine Eq.trans ?_ (single (n+1) i (share n (A v)))
    apply congrArg (tot (n+1))
    funext j
    by_cases hji : j = i
    · simp [ins, hji]
    · simp [ins, hji, h, shareZ]
  unfold ptr
  simp only [e, scale]

theorem ptrPure (A : Ker X S) (h : A X.z = 0) : ptr X n (pure0 X n A) = A := by
  funext v
  unfold ptr
  refine Eq.trans ?_ (single (n+1) 0 (A v))
  apply congrArg (tot (n+1))
  funext i
  by_cases hi : i = 0
  · simp [pure0, ins, hi]
  · simp [pure0, ins, hi, Ne.symm hi, h]

theorem liftZ (K : X.V → X.V) (h : K X.z = X.z) :
    lift X n K (reg X n).z = (reg X n).z := by
  funext i
  exact h

omit [Sub S] [LE S] [Scale S] in
theorem pullTrace (K : X.V → X.V) (h : K X.z = X.z) (A : Ker (reg X n) S) :
    ptr X n (A ∘ lift X n K) = ptr X n A ∘ K := by
  have e (v : X.V) (i : Fin (n+1)) :
      lift X n K (ins X n i v) = ins X n i (K v) := by
    funext j
    by_cases hji : j = i <;> simp [lift, ins, hji, h]
  funext v
  simp only [ptr, Function.comp_apply, e]

theorem pullFlat (K : X.V → X.V) (A : Ker X S) :
    flat X n A ∘ lift X n K = flat X n (A ∘ K) := by rfl

theorem ptrPlus (A B : Ker (reg X n) S) :
    ptr X n (plus A B) = plus (ptr X n A) (ptr X n B) := by
  funext v
  exact totPlus (n+1) (fun i => A (ins X n i v)) (fun i => B (ins X n i v))

theorem ptrP {A : Ker (reg X n) S} (h : Pos (reg X n) A) :
    Pos X (ptr X n A) := by
  constructor
  · simp only [ptr, insZ, h.1, totZ]
  · intro v; exact totP _ (fun i => h.2 (ins X n i v))

theorem flatP {A : Ker X S} (h : Pos X A) :
    Pos (reg X n) (flat X n A) := by
  constructor
  · change tot (n+1) (fun _ => share n (A X.z)) = 0
    rw [h.1, shareZ, totZ]
  · intro v; exact totP _ (fun i => shareP n (h.2 (v i)))

omit [Add S] [Sub S] [Scale S] in
theorem pureP {A : Ker X S} (h : Pos X A) :
    Pos (reg X n) (pure0 X n A) := ⟨h.1, fun v => h.2 (v 0)⟩

omit [Add S] [Sub S] [Scale S] in
theorem pullP (K : X.V → X.V) (k : K X.z = X.z) {A : Ker X S} (h : Pos X A) :
    Pos X (A ∘ K) := by
  exact ⟨by simp only [Function.comp_apply, k, h.1], fun v => h.2 _⟩

theorem plusP {A B : Ker X S} (a : Pos X A) (b : Pos X B) :
    Pos X (plus A B) := by
  exact ⟨by simp only [plus, a.1, b.1, addZ], fun v => posAdd (a.2 _) (b.2 _)⟩

theorem slackP {A B : Ker X S} (a : Pos X A) (b : Pos X B) (h : Dom X A B) :
    Pos X (minus B A) := by
  exact ⟨by simp only [minus, a.1, b.1, subZ], fun v => subP (h v)⟩


/-- One recursive step. Z is the pre-output marginal after the old
    filters. W is the previous surviving operator, T the new one. -/
theorem fill (k d : Nat) {C W : Ker X S}
    {Z : Ker (reg X k) S} {T : Ker (reg (reg X k) d) S}
    (c : Pos X C) (w : Pos X W) (hw : Dom X W C)
    (z : Pos (reg X k) Z) (hz : ptr X k Z = W)
    (ht : Dom (reg (reg X k) d) T (flat (reg X k) d Z)) :
    let Y := plus Z (pure0 X k (minus C W))
    let B := flat (reg X k) d Y
    Pos (reg (reg X k) d) B ∧
    Dom (reg (reg X k) d) T B ∧
    flat (reg X k) d (ptr (reg X k) d B) = B ∧
    ptr X k (ptr (reg X k) d B) = C := by
  intro Y B
  have a := slackP X w c hw
  have b := pureP X k a
  have y : Pos (reg X k) Y := plusP _ z b
  have h : ptr (reg X k) d B = Y := ptrFlat _ _ _ y.1
  refine ⟨flatP _ _ y, ?_, ?_, ?_⟩
  · intro v
    apply chain (ht v)
    have e (u : (reg X k).V) : Z u ≤ Y u := by
      have t := mono (refl (Z u)) (b.2 u)
      rw [addZ] at t
      exact t
    exact totLe (n := d+1) (fun i => shareMono d (e (v i)))
  · rw [h]
  · rw [h, show Y = plus Z (pure0 X k (minus C W)) from rfl,
         ptrPlus, ptrPure _ _ _ a.1, hz]
    funext v; exact cancel (hw v)

/-- Newest laboratory first. Physical dimensions are one plus the indices. -/
structure Slot where
  input : Nat
  output : Nat

def lab (p : Slot) : Space := reg (reg X p.input) p.output

def closeLab (p : Slot) (A : Ker (lab X p) S) : Ker X S :=
  ptr X p.input (ptr (reg X p.input) p.output A)

def repl (p : Slot) (A : Ker (lab X p) S) : Ker (lab X p) S :=
  flat (reg X p.input) p.output (ptr (reg X p.input) p.output A)

def extendMap (p : Slot) (K : X.V → X.V) : (lab X p).V → (lab X p).V :=
  lift (reg X p.input) p.output (lift X p.input K)

omit [Sub S] [LE S] [Scale S] in
theorem protrude (p : Slot) {L : X.V → X.V} (h : L X.z = X.z)
    (A : Ker (lab X p) S) :
    closeLab X p (A ∘ extendMap X p L) = closeLab X p A ∘ L := by
  unfold closeLab extendMap
  rw [pullTrace _ _ _ (liftZ _ _ _ h), pullTrace _ _ _ h]

def prefixV : List Slot → Space
  | [] => X
  | p :: t => lab (prefixV t) p

/-- Repeated trace over all appended registers. -/
def root : (t : List Slot) → Ker (prefixV X t) S → Ker X S
  | [], A => A
  | p :: t, A => root t (closeLab (prefixV X t) p A)

/-- Every original output condition holds on the completed object. -/
def valid : (t : List Slot) → Ker (prefixV X t) S → Prop
  | [], A => Pos X A
  | p :: t, A =>
      Pos (prefixV X (p :: t)) A ∧ repl (prefixV X t) p A = A ∧
      valid t (closeLab (prefixV X t) p A)

/-- Index L is the actual cumulative pullback, acting first on the
    argument of the surviving kernel. The local inequalities involve
    only the original marginal, never the evolving repaired one. -/
inductive Clips : (t : List Slot) → Ker (prefixV X t) S →
    ((prefixV X t).V → (prefixV X t).V) → Prop
  | base (A : Ker X S) : Clips [] A id
  | step {p : Slot} {t : List Slot}
      {A : Ker (lab (prefixV X t) p) S}
      {K : (lab (prefixV X t) p).V → (lab (prefixV X t) p).V}
      {L : (prefixV X t).V → (prefixV X t).V}
      (z : K (lab (prefixV X t) p).z = (lab (prefixV X t) p).z)
      (h : Dom (lab (prefixV X t) p) (A ∘ K) (repl (prefixV X t) p A))
      (seq : Clips t (closeLab (prefixV X t) p A) L) :
      Clips (p :: t) A (K ∘ extendMap (prefixV X t) p L)

theorem complete {t : List Slot} {A : Ker (prefixV X t) S}
    {L : (prefixV X t).V → (prefixV X t).V}
    (cl : Clips X t A L) (pa : Pos (prefixV X t) A) :
    L (prefixV X t).z = (prefixV X t).z ∧
    ∃ C : Ker (prefixV X t) S, Pos (prefixV X t) C ∧ valid X t C ∧
      root X t C = root X t A ∧ Dom (prefixV X t) (A ∘ L) C := by
  induction cl with
  | base A =>
    exact ⟨rfl, A, pa, pa, rfl, fun v => refl (A v)⟩
  | @step p t A K L z h seq ih =>
    let P := prefixV X t
    let U := reg P p.input
    let V := lab P p
    have u : Pos U (ptr U p.output A) := ptrP U _ pa
    have prev : Pos P (closeLab P p A) := ptrP _ _ u
    obtain ⟨l, C, c, vc, rc, dom⟩ := ih prev
    have lk := liftZ P p.input L l
    have zk : extendMap P p L V.z = V.z := liftZ U p.output _ lk
    refine ⟨Eq.trans (congrArg K zk) z, ?_⟩
    let Z := ptr U p.output A ∘ lift P p.input L
    let W := closeLab P p A ∘ L
    let T := A ∘ K ∘ extendMap P p L
    have w : Pos P W := pullP _ _ l prev
    have zz : Pos U Z := pullP _ _ lk u
    have zw : ptr P p.input Z = W := pullTrace _ _ L l _
    have ht : Dom V T (flat U p.output Z) := by
      unfold Z
      rw [← pullFlat]
      exact fun v => h (extendMap P p L v)
    let B := flat U p.output (plus Z (pure0 P p.input (minus C W)))
    obtain ⟨pb, db, fb, cb⟩ := fill P p.input p.output c w dom zz zw ht
    have q : closeLab P p B = C := cb
    refine ⟨B, pb, ⟨pb, fb, ?_⟩, ?_, db⟩
    · exact q.symm ▸ vc
    · change root X t (closeLab P p B) = root X t (closeLab P p A)
      rw [q]
      exact rc


/-- Subnormalized prefix data allowing auxiliary systems to be forgotten.
    At the new laboratory W need only be dominated by the prescribed
    output extension of some Z. The previous W is obtained from Z.
    It need not be the partial trace of the new W. -/
inductive Guided : (t : List Slot) → Ker (prefixV X t) S → Ker X S → Prop
  | base {A : Ker X S} (p : Pos X A) : Guided [] A A
  | step {p : Slot} {t : List Slot} {A : Ker X S}
      {W : Ker (lab (prefixV X t) p) S}
      {Z : Ker (reg (prefixV X t) p.input) S}
      (w : Pos (lab (prefixV X t) p) W)
      (z : Pos (reg (prefixV X t) p.input) Z)
      (bound : Dom (lab (prefixV X t) p) W
        (flat (reg (prefixV X t) p.input) p.output Z))
      (prev : Guided t (ptr (prefixV X t) p.input Z) A) :
      Guided (p :: t) W A

theorem completeGuided {t : List Slot} {W : Ker (prefixV X t) S} {A : Ker X S}
    (g : Guided X t W A) :
    ∃ C : Ker (prefixV X t) S, Pos (prefixV X t) C ∧ valid X t C ∧
      root X t C = A ∧ Dom (prefixV X t) W C := by
  induction g with
  | @base A p => exact ⟨A, p, p, rfl, fun v => refl _⟩
  | @step p t A W Z _ z bound _ ih =>
    let P := prefixV X t
    let U := reg P p.input
    let D := ptr P p.input Z
    obtain ⟨C, c, vc, rc, dc⟩ := ih
    have d : Pos P D := ptrP _ _ z
    let B := flat U p.output (plus Z (pure0 P p.input (minus C D)))
    obtain ⟨pb, db, fb, cb⟩ := fill P p.input p.output c d dc z rfl bound
    have q : closeLab P p B = C := cb
    refine ⟨B, pb, ⟨pb, fb, ?_⟩, ?_, db⟩
    · exact q.symm ▸ vc
    · change root X t (closeLab P p B) = A
      rw [q]
      exact rc

/-- Final unconstrained output. This constructs the full positive state
    dominating the surviving substate with its exact root and all comb
    constraints. For X a scalar line take the value of the root at 1. -/
theorem completeFuture {t : List Slot} (f : Nat)
    {R : Ker (reg (prefixV X t) f) S} {A : Ker X S}
    (pr : Pos (reg (prefixV X t) f) R)
    (g : Guided X t (ptr (prefixV X t) f R) A) :
    ∃ σ : Ker (reg (prefixV X t) f) S,
      Pos (reg (prefixV X t) f) σ ∧ Dom (reg (prefixV X t) f) R σ ∧
      valid X t (ptr (prefixV X t) f σ) ∧ root X t (ptr (prefixV X t) f σ) = A := by
  let P := prefixV X t
  obtain ⟨C, c, vc, rc, dc⟩ := completeGuided X g
  let B := ptr P f R
  have b : Pos P B := ptrP _ _ pr
  let D := minus C B
  have d : Pos P D := slackP _ b c dc
  let σ := plus R (pure0 P f D)
  have e : ptr P f σ = C := by
    rw [show σ = plus R (pure0 P f D) from rfl, ptrPlus, ptrPure _ _ _ d.1]
    funext v; exact cancel (dc v)
  have r := pureP P f d
  refine ⟨σ, plusP _ pr r, ?_, ?_, ?_⟩
  · intro v
    have h := mono (refl (R v)) (r.2 v)
    rwa [addZ] at h
  · rw [show ptr (prefixV X t) f σ = C from e]
    exact vc
  · rw [show ptr (prefixV X t) f σ = C from e]
    exact rc


/- Flat replacement. Integer multiples are written as constant sums. -/

theorem totSwap (m q : Nat) (f : Fin m → Fin q → S) :
    tot m (fun i => tot q (f i)) =
    tot q (fun j => tot m (fun i => f i j)) := by
  induction m with
  | zero => simp only [tot, totZ]
  | succ m ih =>
    simp only [tot]
    rw [ih (fun i => f i.succ)]
    exact Eq.symm (totPlus _ (f 0) (fun j => tot m (fun i => f i.succ j)))

def times (q : Nat) (x : S) := tot q (fun _ => x)

theorem timesLe (q : Nat) {x y : S} (h : x ≤ y) : times q x ≤ times q y :=
  totLe (fun _ => h)

theorem flatCancel (A : Ker X S) (v : (reg X n).V) :
    times (n+1) (flat X n A v) = tot (n+1) (fun i => A (v i)) := by
  unfold times flat
  rw [totSwap (n+1) (n+1) (fun _ i => share n (A (v i)))]
  simp only [scale]

theorem diagLe {q : Nat} (b : Fin q → S) (j : Fin q) (h : ∀ i, 0 ≤ b i) :
    b j ≤ tot q b := by
  have u := single q j (b j)
  apply Eq.mp (congrArg (fun x => x ≤ tot q b) u)
  apply totLe
  intro i
  by_cases eq : i = j
  · rw [if_pos eq, eq]
    exact refl _
  · rw [if_neg eq]
    exact h i

/-- This is the finite upper bound on a nonnegative quadratic form
    evaluated at a sum of components. b is its real polarized kernel.
    The pair condition is positivity on differences of components. -/
theorem componentSum {q : Nat} (b : Fin q → Fin q → S) (a : Fin q → S)
    (pair : ∀ i j, b i j + b j i ≤ a i + a j)
    (half : ∀ {x y : S}, x+x ≤ y+y → x ≤ y) :
    tot q (fun i => tot q (b i)) ≤ times q (tot q a) := by
  have u := totLe (n := q) (f := fun i => tot q (fun j => b i j + b j i))
    (g := fun i => tot q (fun j => a i + a j))
    (fun i => totLe (fun j => pair i j))
  have l : tot q (fun i => tot q (fun j => b i j + b j i)) =
      tot q (fun i => tot q (b i)) + tot q (fun i => tot q (b i)) := by
    have e (i : Fin q) := totPlus q (b i) (fun j => b j i)
    simp only [e]
    rw [totPlus q (fun i => tot q (b i)) (fun i => tot q (fun j => b j i)),
        ← totSwap q q b]
  have r : tot q (fun i => tot q (fun j => a i + a j)) =
      times q (tot q a) + times q (tot q a) := by
    have e (i : Fin q) := totPlus q (fun _ => a i) a
    simp only [e]
    rw [totPlus q (fun i => tot q (fun _ => a i)) (fun _ => tot q a),
        totSwap q q (fun i _ => a i)]
    rfl
  rw [l, r] at u
  exact half u

/-- Flat reset E(R) ≥ R / d², d = n+1. For a matrix R use
    b i j = Re ⟨v_i,R v_j⟩ with v_i supported on basis slice i.
    The expansion is the quadratic identity on the sum of the slices. -/
theorem resetDom (R : Ker (reg X n) S) (pr : Pos (reg X n) R)
    (half : ∀ {x y : S}, x+x ≤ y+y → x ≤ y)
    (v : (reg X n).V) (b : Fin (n+1) → Fin (n+1) → S)
    (expansion : R v = tot (n+1) (fun i => tot (n+1) (b i)))
    (pair : ∀ i j, b i j + b j i ≤ R (ins X n i (v i)) + R (ins X n j (v j))) :
    R v ≤ times (n+1) (times (n+1) (flat X n (ptr X n R) v)) := by
  rw [expansion, flatCancel]
  apply chain (componentSum b (fun i => R (ins X n i (v i))) pair half)
  apply timesLe
  apply totLe
  intro i
  exact diagLe (fun j => R (ins X n j (v i))) i (fun j => pr.2 _)


/- Discard an old auxiliary register beneath one or two later registers.
   These are basis evaluations of the physical partial traces.
   h,k,d index the old auxiliary, new input and new output. -/

theorem shareTot (a m : Nat) (f : Fin m → S) :
    tot m (fun i => share a (f i)) = share a (tot m f) := by
  induction m with
  | zero => rw [tot, tot, shareZ]
  | succ m ih =>
    rw [tot, tot, shareAdd, ih (fun i => f i.succ)]

def underOne (h k : Nat) (a : Fin (h+1)) (v : (reg X k).V) :
    (reg (reg X h) k).V := fun i => ins X h a (v i)

def underTwo (h k d : Nat) (a : Fin (h+1)) (v : (reg (reg X k) d).V) :
    (reg (reg (reg X h) k) d).V := fun i => underOne X h k a (v i)

def forgetOne (h k : Nat) (Y : Ker (reg (reg X h) k) S) : Ker (reg X k) S :=
  fun v => tot (h+1) (fun i => Y (underOne X h k i v))

def forgetTwo (h k d : Nat) (Y : Ker (reg (reg (reg X h) k) d) S) :
    Ker (reg (reg X k) d) S :=
  fun v => tot (h+1) (fun i => Y (underTwo X h k d i v))

theorem underIns (h k : Nat) (a : Fin (h+1)) (i : Fin (k+1)) (v : X.V) :
    underOne X h k a (ins X k i v) = ins (reg X h) k i (ins X h a v) := by
  funext j
  by_cases e : j = i
  · simp [underOne, ins, e]
  · change ins X h a (if j = i then v else X.z) =
           (if j = i then ins X h a v else (reg X h).z)
    rw [if_neg e, if_neg e, insZ]

theorem ptrForget (h k : Nat) (Y : Ker (reg (reg X h) k) S) :
    ptr X k (forgetOne X h k Y) = ptr X h (ptr (reg X h) k Y) := by
  funext v
  simp only [ptr, forgetOne, underIns]
  exact totSwap (k+1) (h+1) (fun i a => Y (ins (reg X h) k i (ins X h a v)))

theorem flatForget (h k d : Nat) (Y : Ker (reg (reg X h) k) S) :
    forgetTwo X h k d (flat (reg (reg X h) k) d Y) =
    flat (reg X k) d (forgetOne X h k Y) := by
  funext v
  unfold forgetTwo flat forgetOne underTwo
  rw [totSwap (h+1) (d+1) (fun a i => share d (Y (underOne X h k a (v i))))]
  simp only [shareTot]

theorem underZero (h k : Nat) (a : Fin (h+1)) :
    underOne X h k a (reg X k).z = (reg (reg X h) k).z := by
  funext i
  exact insZ X h a

theorem forgetOneP {h k : Nat} {Y : Ker (reg (reg X h) k) S}
    (p : Pos (reg (reg X h) k) Y) : Pos (reg X k) (forgetOne X h k Y) := by
  constructor
  · simp only [forgetOne, underZero, p.1, totZ]
  · intro v
    exact totP _ (fun _ => p.2 _)

theorem forgetTwoP {h k d : Nat} {Y : Ker (reg (reg (reg X h) k) d) S}
    (p : Pos (reg (reg (reg X h) k) d) Y) :
    Pos (reg (reg X k) d) (forgetTwo X h k d Y) := by
  constructor
  · have z (a : Fin (h+1)) :
        underTwo X h k d a (reg (reg X k) d).z = (reg (reg (reg X h) k) d).z := by
      funext i
      exact underZero X h k a
    simp only [forgetTwo, z, p.1, totZ]
  · intro v
    exact totP _ (fun _ => p.2 _)

theorem forgetBound {h k d : Nat} {Y : Ker (reg (reg (reg X h) k) d) S}
    {Z : Ker (reg (reg X h) k) S}
    (b : Dom _ Y (flat (reg (reg X h) k) d Z)) :
    Dom _ (forgetTwo X h k d Y) (flat (reg X k) d (forgetOne X h k Z)) := by
  rw [← flatForget]
  intro v
  exact totLe (n := h+1) (fun i => b (underTwo X h k d i v))

/-- W is the dilated output after forgetting only the newest auxiliary.
    R is the projected input with all previous auxiliaries present.
    The guide for the previous laboratory must end at the prior marginal. -/
theorem guideStep {t : List Slot} {p : Slot} {h : Nat}
    {R W : Ker (lab (reg (prefixV X t) h) p) S} {A : Ker X S}
    (r : Pos _ R) (w : Pos _ W)
    (b : Dom _ W (repl (reg (prefixV X t) h) p R))
    (prior : Guided X t (ptr (prefixV X t) h
      (closeLab (reg (prefixV X t) h) p R)) A) :
    Guided X (p :: t) (forgetTwo (prefixV X t) h p.input p.output W) A := by
  let P := prefixV X t
  let Y := ptr (reg (reg P h) p.input) p.output R
  have y : Pos _ Y := ptrP _ _ r
  apply Guided.step (Z := forgetOne P h p.input Y)
  · exact forgetTwoP P w
  · exact forgetOneP P y
  · exact forgetBound P b
  · rw [ptrForget]
    exact prior


/- Local preparation into the positive slack. The input data include
   the prepared kernel and its normalization, even for a zero slack. -/

variable [Mul S]

def scaleK (t : S) (A : Ker X S) : Ker X S := fun x => t*A x

theorem prepare {R A ω : Ker X S} {K : X.V → X.V} {b h : S}
    (r : Pos X R) (w : Pos X ω) (a : Dom X R A) (z : K X.z = X.z)
    (slack : scaleK X h ω = minus (A ∘ K) (R ∘ K))
    (b0 : 0 ≤ b) (bh : b ≤ h)
    (mul : ∀ {x y z : S}, x ≤ y → 0 ≤ z → x*z ≤ y*z)
    (zero : ∀ t : S, t*0 = 0) (zeroL : ∀ t : S, 0*t = 0) :
    let W := plus (R ∘ K) (scaleK X b ω)
    Pos X W ∧ Dom X W (A ∘ K) := by
  intro W
  have p : Pos X (scaleK X b ω) := by
    refine ⟨by rw [scaleK, w.1, zero], ?_⟩
    intro v
    have q := mul b0 (w.2 v)
    rw [zeroL] at q
    exact q
  refine ⟨plusP X (pullP X _ z r) p, ?_⟩
  intro v
  have m : scaleK X b ω v ≤ scaleK X h ω v := mul bh (w.2 v)
  rw [slack] at m
  have l := mono (refl (R (K v))) m
  simp only [minus, Function.comp_apply, cancel (a (K v))] at l
  exact l


/-- Combined positive preparation and guide update. b,h stand for
    the two masses Tr(R(K−K²)) and Tr(S−KRK), respectively. -/
theorem preparedStep {t : List Slot} {p : Slot} {h : Nat}
    {R A ω : Ker (lab (reg (prefixV X t) h) p) S}
    {K : (lab (reg (prefixV X t) h) p).V → (lab (reg (prefixV X t) h) p).V}
    {b u : S} {base : Ker X S}
    (r : Pos _ R) (w : Pos _ ω) (a : Dom _ R A)
    (z : K (lab (reg (prefixV X t) h) p).z = (lab (reg (prefixV X t) h) p).z)
    (target : A ∘ K = repl (reg (prefixV X t) h) p R)
    (slack : scaleK _ u ω = minus (A ∘ K) (R ∘ K))
    (b0 : 0 ≤ b) (bh : b ≤ u)
    (mul : ∀ {x y z : S}, x ≤ y → 0 ≤ z → x*z ≤ y*z)
    (zero : ∀ x : S, x*0 = 0) (zeroL : ∀ x : S, 0*x = 0)
    (prior : Guided X t (ptr (prefixV X t) h
      (closeLab (reg (prefixV X t) h) p R)) base) :
    Guided X (p :: t) (forgetTwo (prefixV X t) h p.input p.output
      (plus (R ∘ K) (scaleK _ b ω))) base := by
  obtain ⟨positive, bound⟩ := prepare _ r w a z slack b0 bh mul zero zeroL
  rw [target] at bound
  exact guideStep X r positive bound prior

end Rounding.Completion

#print axioms Rounding.Completion.zeroA
#print axioms Rounding.Completion.posAdd
#print axioms Rounding.Completion.totZ
#print axioms Rounding.Completion.totP
#print axioms Rounding.Completion.totLe
#print axioms Rounding.Completion.totPlus
#print axioms Rounding.Completion.single
#print axioms Rounding.Completion.insZ
#print axioms Rounding.Completion.ptrFlat
#print axioms Rounding.Completion.ptrPure
#print axioms Rounding.Completion.liftZ
#print axioms Rounding.Completion.pullTrace
#print axioms Rounding.Completion.pullFlat
#print axioms Rounding.Completion.ptrPlus
#print axioms Rounding.Completion.ptrP
#print axioms Rounding.Completion.flatP
#print axioms Rounding.Completion.pureP
#print axioms Rounding.Completion.pullP
#print axioms Rounding.Completion.plusP
#print axioms Rounding.Completion.slackP
#print axioms Rounding.Completion.fill
#print axioms Rounding.Completion.protrude
#print axioms Rounding.Completion.complete
#print axioms Rounding.Completion.completeGuided
#print axioms Rounding.Completion.completeFuture
#print axioms Rounding.Completion.totSwap
#print axioms Rounding.Completion.timesLe
#print axioms Rounding.Completion.flatCancel
#print axioms Rounding.Completion.diagLe
#print axioms Rounding.Completion.componentSum
#print axioms Rounding.Completion.resetDom
#print axioms Rounding.Completion.shareTot
#print axioms Rounding.Completion.underIns
#print axioms Rounding.Completion.ptrForget
#print axioms Rounding.Completion.flatForget
#print axioms Rounding.Completion.underZero
#print axioms Rounding.Completion.forgetOneP
#print axioms Rounding.Completion.forgetTwoP
#print axioms Rounding.Completion.forgetBound
#print axioms Rounding.Completion.guideStep
#print axioms Rounding.Completion.prepare
#print axioms Rounding.Completion.preparedStep
