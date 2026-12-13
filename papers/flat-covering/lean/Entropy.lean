import Std

/-!
Conditional certificate for the three-direction entropy argument.
No probability axioms are added to Lean. The entropy laws, the independent
copy entropy equation and the required marginal equalities are hypotheses.
All XOR dependencies below are derived pointwise for arbitrary bit strings.
-/

namespace CubeEntropy

/-- Properties used of the scalar order. Ordinary real addition and ≤ qualify. -/
class RankOrder (K : Type) [Add K] [LE K] : Prop
    extends Std.Associative (α:=K) (· + ·), Std.Commutative (α:=K) (· + ·) where
  refl : ∀ a : K, a ≤ a
  trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  add : ∀ {a b c d : K}, a ≤ b → c ≤ d → a + c ≤ b + d
  cancel : ∀ {a b c : K}, c+a ≤ c+b → a ≤ b

variable {K : Type} [Add K] [LE K] [RankOrder K]
variable {Ω ι α β γ δ : Type}

def twice (x : K) := x+x
def three (x : K) := x+x+x
def five (x : K) := three x + twice x
def thirteen (x : K) := five x + five x + three x

omit [Add K] [RankOrder K] in
theorem rearrange {a b c d : K} (h : b ≤ c) (ha : a = b) (hd : c = d) : a ≤ d := by
  rw [ha,← hd]
  exact h

theorem add2 {a b : K} (h : a ≤ b) : twice a ≤ twice b := RankOrder.add h h
theorem add3 {a b : K} (h : a ≤ b) : three a ≤ three b := RankOrder.add (add2 h) h

/-- Algebraic certificate for averaged scalar quantities. -/
theorem averaged (h a b e f : K) (copy : three h + e ≤ twice f + five a)
    (cross : f + b ≤ twice e) (dirs : e ≤ twice a) (anchor : h ≤ b+a) :
    five h ≤ thirteen a := by
  apply RankOrder.cancel (c:=twice f + twice b + twice (twice e))
  apply rearrange (RankOrder.add copy (RankOrder.add (add2 cross)
    (RankOrder.add (add3 dirs) (add2 anchor)))) <;>
    simp only [thirteen,five,three,twice] <;> ac_rfl

def pair (A : Ω → α) (B : Ω → β) := fun w => (A w,B w)
def Determines (A : Ω → α) (B : Ω → β) :=
  ∀ u v, A u = A v → B u = B v

/-- Monotonicity, subadditivity and submodularity for a shared function.
The third law is H(A,B)+H(D) ≤ H(A)+H(B) if both A and B determine D. -/
structure Shannon (H : {T : Type} → (Ω → T) → K) : Prop where
  monotone : ∀ {α β : Type} (A : Ω → α) (B : Ω → β), Determines A B → H B ≤ H A
  subadd : ∀ {α β : Type} (A : Ω → α) (B : Ω → β), H (pair A B) ≤ H A + H B
  shared : ∀ {α β δ : Type} (A : Ω → α) (B : Ω → β) (D : Ω → δ),
    Determines A D → Determines B D → H (pair A B) + H D ≤ H A + H B

variable {H : {T : Type} → (Ω → T) → K}

theorem joint (s : Shannon H) (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (h : Determines (pair A B) C) : H C ≤ H A + H B :=
  RankOrder.trans (s.monotone _ _ h) (s.subadd A B)

theorem common (s : Shannon H) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ)
    (h : Determines (pair A B) C) (ha : Determines A D) (hb : Determines B D) :
    H C + H D ≤ H A + H B :=
  RankOrder.trans (RankOrder.add (s.monotone _ _ h) (RankOrder.refl (H D))) (s.shared A B D ha hb)

abbrev StringVar (Ω ι : Type) := Ω → ι → Bool
def plus (A B : StringVar Ω ι) : StringVar Ω ι := fun w j => A w j ^^ B w j
local infixl:65 " ⊞ " => plus

theorem peel {A B : StringVar Ω ι} {u v : Ω}
    (ha : A u = A v) (hs : (A ⊞ B) u = (A ⊞ B) v) : B u = B v := by
  funext j
  have he := congrFun hs j
  simp only [plus,ha,Bool.xor_right_inj] at he
  exact he

theorem strip {A B : StringVar Ω ι} {u v : Ω}
    (hb : B u = B v) (hs : (A ⊞ B) u = (A ⊞ B) v) : A u = A v := by
  funext j
  have he := congrFun hs j
  simp only [plus,hb,Bool.xor_left_inj] at he
  exact he

theorem sum_eq {A B : StringVar Ω ι} {u v : Ω}
    (ha : A u = A v) (hb : B u = B v) : (A ⊞ B) u = (A ⊞ B) v := by
  funext j
  simp only [plus,ha,hb]

theorem swap_tail (A B C : StringVar Ω ι) : A ⊞ B ⊞ C = A ⊞ C ⊞ B := by
  funext w j
  simp only [plus,Bool.xor_assoc,Bool.xor_comm (B w j) (C w j)]

theorem cancel_both (A B C D : StringVar Ω ι) :
    (A ⊞ C) ⊞ (B ⊞ C ⊞ D) = A ⊞ B ⊞ D := by
  funext w j
  simp only [plus]
  cases A w j <;> cases B w j <;> cases C w j <;> cases D w j <;> decide

theorem cancel_both' (A B C D : StringVar Ω ι) :
    (A ⊞ C ⊞ D) ⊞ (B ⊞ C) = A ⊞ B ⊞ D := by
  funext w j
  simp only [plus]
  cases A w j <;> cases B w j <;> cases C w j <;> cases D w j <;> decide

def tupleR (X X' B C : StringVar Ω ι) := pair (pair (X ⊞ C) (X' ⊞ C)) B
def tupleP (X X' B C : StringVar Ω ι) := pair (X ⊞ C) (X' ⊞ C ⊞ B)
def tupleQ (X X' B C : StringVar Ω ι) := pair (X ⊞ C ⊞ B) (X' ⊞ C)

theorem recover_xx' (X X' B : StringVar Ω ι) (given : Determines X' B) :
    Determines (pair (X ⊞ X' ⊞ B) (X ⊞ B)) (pair X X') := by
  intro u v e
  obtain ⟨h1,h2⟩ := Prod.mk.inj e
  rw [swap_tail X X' B] at h1
  have hX' := peel h2 h1
  have hX := strip (given u v hX') h2
  exact Prod.ext hX hX'

theorem recover_pair (X X' B C : StringVar Ω ι) (given : Determines X C) :
    Determines (pair X (tupleR X X' B C)) (pair X X') := by
  intro u v e
  obtain ⟨hX,hr⟩ := Prod.mk.inj e
  have hX'C := (Prod.mk.inj (Prod.mk.inj hr).1).2
  have hX' := strip (given u v hX) hX'C
  exact Prod.ext hX hX'

theorem recover_r (X X' B C : StringVar Ω ι) :
    Determines (pair (tupleP X X' B C) (tupleQ X X' B C)) (tupleR X X' B C) := by
  intro u v e
  obtain ⟨hp,hq⟩ := Prod.mk.inj e
  obtain ⟨l,_⟩ := Prod.mk.inj hp
  obtain ⟨m,n⟩ := Prod.mk.inj hq
  have hb := peel l m
  exact Prod.ext (Prod.ext l n) hb

theorem p_shared (X X' B C : StringVar Ω ι) :
    Determines (tupleP X X' B C) (X ⊞ X' ⊞ B) := by
  intro u v e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  rw [← cancel_both X X' C B]
  exact sum_eq l r

theorem q_shared (X X' B C : StringVar Ω ι) :
    Determines (tupleQ X X' B C) (X ⊞ X' ⊞ B) := by
  intro u v e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  rw [← cancel_both' X X' C B]
  exact sum_eq l r

/-- Only the following entropy equalities and deterministic dependencies of
the conditional copy are needed. No construction of a probability law here. -/
structure Copy (H : {T : Type} → (Ω → T) → K) (X X' B C : StringVar Ω ι) : Prop where
  from_X_B : Determines X B
  from_X_C : Determines X C
  from_copy_B : Determines X' B
  joint_entropy : H (pair X X') + H (pair B C) = twice (H X)
  marginal_C : H (X' ⊞ C) = H (X ⊞ C)
  marginal_CB : H (X' ⊞ C ⊞ B) = H (X ⊞ C ⊞ B)

def E (H : {T : Type} → (Ω → T) → K) (X B C : StringVar Ω ι) :=
  H (pair B (X ⊞ C))
def S (H : {T : Type} → (Ω → T) → K) (X B C : StringVar Ω ι) :=
  H (X ⊞ C) + H (X ⊞ C ⊞ B)

theorem copy_algebra {n z r p q e f h a c d : K} (hn : n + f = twice h)
    (hx : n ≤ z+a) (hr : n+e ≤ h+r) (hpq : r+z ≤ p+q)
    (hp : p ≤ c+d) (hq : q ≤ d+c) :
    three h + e ≤ twice f + (a + twice (c+d)) := by
  have h1 := RankOrder.add (RankOrder.add hx hr) (RankOrder.add hpq (RankOrder.add hp hq))
  have h2 := RankOrder.add h1 (RankOrder.refl (twice f))
  apply RankOrder.cancel (c:=h+r+z+p+q)
  apply rearrange h2
  · have hh : h+r+z+p+q+(three h+e) = twice (twice h)+(r+z+p+q+e) := by
      simp only [three,twice]; ac_rfl
    rw [hh,← hn]
    simp only [twice]
    ac_rfl
  · simp only [twice]; ac_rfl

/-- The single-pair inequality. X, X', B, C are bit strings observed in
one experiment. No symmetry across directions is assumed. -/
theorem copy_bound (s : Shannon H) {X X' B C : StringVar Ω ι} (cp : Copy H X X' B C) :
    three (H X) + E H X B C ≤ twice (H (pair B C)) + (H (X ⊞ B) + twice (S H X B C)) := by
  have hx := joint s _ _ _ (recover_xx' X X' B cp.from_copy_B)
  have hr := common s X (tupleR X X' B C) (pair X X') (pair B (X ⊞ C))
    (recover_pair X X' B C cp.from_X_C)
    (by
      intro u v e
      have hb := cp.from_X_B u v e
      have hxc := sum_eq e (cp.from_X_C u v e)
      exact Prod.ext hb hxc)
    (by
      intro u v e
      obtain ⟨h,hb⟩ := Prod.mk.inj e
      exact Prod.ext hb (Prod.mk.inj h).1)
  have hpq := common s _ _ _ _ (recover_r X X' B C) (p_shared X X' B C) (q_shared X X' B C)
  have hp := s.subadd (X ⊞ C) (X' ⊞ C ⊞ B)
  have hq := s.subadd (X ⊞ C ⊞ B) (X' ⊞ C)
  change H (tupleP X X' B C) ≤ _ at hp
  change H (tupleQ X X' B C) ≤ _ at hq
  rw [cp.marginal_CB] at hp
  rw [cp.marginal_C] at hq
  exact copy_algebra cp.joint_entropy hx hr hpq hp hq

theorem anchor_bound (s : Shannon H) (X B : StringVar Ω ι) :
    H X ≤ H B + H (X ⊞ B) := by
  apply joint s
  intro u v e
  obtain ⟨hb,hx⟩ := Prod.mk.inj e
  exact strip hb hx

theorem direction_bound (s : Shannon H) (X B C : StringVar Ω ι) :
    E H X B C ≤ S H X B C := by
  apply joint s
  intro u v e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have hb := peel l r
  exact Prod.ext hb l

theorem cross_bound (s : Shannon H) (X B C D : StringVar Ω ι) :
    H (pair B C) + H B ≤ E H X B D + E H X B (C ⊞ D) := by
  apply common s
  · intro u v e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    obtain ⟨hb,hxd⟩ := Prod.mk.inj h1
    have hxcd := (Prod.mk.inj h2).2
    have he : X ⊞ (C ⊞ D) = X ⊞ D ⊞ C := by
      rw [swap_tail X D C]
      funext w j
      simp only [plus,Bool.xor_assoc]
    rw [he] at hxcd
    have hc := peel hxd hxcd
    exact Prod.ext hb hc
  · intro u v e
    exact (Prod.mk.inj e).1
  · intro u v e
    exact (Prod.mk.inj e).1

theorem coset_bound (s : Shannon H) {X X' B C : StringVar Ω ι} (cp : Copy H X X' B C)
    (D : StringVar Ω ι) :
    five (H X) + E H X B C ≤ three (H (X ⊞ B)) + twice (S H X B C) +
      twice (E H X B D + E H X B (C ⊞ D)) := by
  have h := RankOrder.add (copy_bound s cp) (RankOrder.add (add2 (cross_bound s X B C D))
    (add2 (anchor_bound s X B)))
  apply RankOrder.cancel (c:= twice (H (pair B C)) + twice (H B))
  apply rearrange h <;> simp only [five,three,twice] <;> ac_rfl

#print axioms averaged
#print axioms copy_bound
#print axioms coset_bound

/-! Finite three-coset derivation of the averaged result. -/

def four (x : K) := twice (twice x)
def seven (x : K) := five x + twice x
def fifteen (x : K) := three (five x)
def thirtyFive (x : K) := seven (five x)

theorem coset_algebra {h a e₁ e₂ e₃ s₁ s₂ s₃ : K}
    (c₁ : five h + e₁ ≤ three a + twice s₁ + twice (e₂+e₃))
    (c₂ : five h + e₂ ≤ three a + twice s₂ + twice (e₁+e₃))
    (c₃ : five h + e₃ ≤ three a + twice s₃ + twice (e₁+e₂))
    (d₁ : e₁ ≤ s₁) (d₂ : e₂ ≤ s₂) (d₃ : e₃ ≤ s₃) :
    fifteen h ≤ five (a + s₁ + s₂ + s₃) + four a := by
  have pack := RankOrder.add (RankOrder.add c₁ (RankOrder.add c₂ c₃))
    (add3 (RankOrder.add d₁ (RankOrder.add d₂ d₃)))
  apply RankOrder.cancel (c:=four (e₁+e₂+e₃))
  apply rearrange pack <;> simp only [fifteen,five,four,three,twice] <;> ac_rfl

abbrev Dir := Fin 8
def dx (i j : Dir) : Dir := ⟨(i.val ^^^ j.val) % 8, Nat.mod_lt _ (by decide)⟩

structure Cube (H : {T : Type} → (Ω → T) → K) (X : StringVar Ω ι)
    (U : Dir → StringVar Ω ι) : Prop where
  linear : ∀ i j, U (dx i j) = U i ⊞ U j
  copies : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∃ X', Copy H X X' (U i) (U j)

def total7 (a : Dir → K) := a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7
def entropyAt (H : {T : Type} → (Ω → T) → K)
    (X : StringVar Ω ι) (U : Dir → StringVar Ω ι) (i : Dir) := H (X ⊞ U i)

variable {X : StringVar Ω ι} {U : Dir → StringVar Ω ι}

theorem one_coset (s : Shannon H) (cube : Cube H X U)
    (i j k l : Dir) (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) (sum : dx j k = l) :
    five (H X) + E H X (U i) (U j) ≤
      three (H (X ⊞ U i)) + twice (S H X (U i) (U j)) +
      twice (E H X (U i) (U k) + E H X (U i) (U l)) := by
  obtain ⟨X',cp⟩ := cube.copies i j hi hj hne
  have h := coset_bound s cp (U k)
  rw [← cube.linear j k,sum] at h
  exact h

theorem fixed_direction (s : Shannon H) (cube : Cube H X U)
    (i j k l : Dir) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : dx j k = l) (hkj : dx k j = l) (hlj : dx l j = k) :
    fifteen (H X) ≤ five (entropyAt H X U i +
      (entropyAt H X U j + entropyAt H X U (dx j i)) +
      (entropyAt H X U k + entropyAt H X U (dx k i)) +
      (entropyAt H X U l + entropyAt H X U (dx l i))) + four (entropyAt H X U i) := by
  have pack := coset_algebra
    (one_coset s cube i j k l hi hj hij hjk)
    (one_coset s cube i k j l hi hk hik hkj)
    (one_coset s cube i l j k hi hl hil hlj)
    (direction_bound s X (U i) (U j))
    (direction_bound s X (U i) (U k))
    (direction_bound s X (U i) (U l))
  unfold entropyAt
  rw [cube.linear j i,cube.linear k i,cube.linear l i]
  have assoc (a b c : StringVar Ω ι) : a ⊞ (b ⊞ c) = a ⊞ b ⊞ c := by
    funext w n
    simp only [plus,Bool.xor_assoc]
  rw [assoc X (U j) (U i),assoc X (U k) (U i),assoc X (U l) (U i)]
  exact pack

theorem triple_reflect (lin : ∀ x y : K, x ≤ y ∨ y ≤ x) {x y : K}
    (h : three x ≤ three y) : x ≤ y := by
  rcases lin x y with hxy|hyx
  · exact hxy
  · exact RankOrder.cancel (c:=twice y) (RankOrder.trans
      (RankOrder.add (add2 hyx) (RankOrder.refl x)) h)

theorem seven_rows (lin : ∀ x y : K, x ≤ y ∨ y ≤ x) (h : K) (a : Dir → K)
    (r1 : fifteen h ≤ five (total7 a) + four (a 1))
    (r2 : fifteen h ≤ five (total7 a) + four (a 2))
    (r3 : fifteen h ≤ five (total7 a) + four (a 3))
    (r4 : fifteen h ≤ five (total7 a) + four (a 4))
    (r5 : fifteen h ≤ five (total7 a) + four (a 5))
    (r6 : fifteen h ≤ five (total7 a) + four (a 6))
    (r7 : fifteen h ≤ five (total7 a) + four (a 7)) :
    thirtyFive h ≤ thirteen (total7 a) := by
  have pack := RankOrder.add (RankOrder.add (RankOrder.add r1 r2) (RankOrder.add r3 r4))
    (RankOrder.add (RankOrder.add r5 r6) r7)
  have row : seven (fifteen h) ≤ seven (five (total7 a)) + four (total7 a) := by
    apply rearrange pack
    · simp only [seven,five,three,twice]; ac_rfl
    · have eq : four (total7 a) = four (a 1) + four (a 2) + four (a 3) +
          four (a 4) + four (a 5) + four (a 6) + four (a 7) := by
        simp only [four,total7,twice]; ac_rfl
      rw [eq]
      simp only [seven,five,three,twice]
      ac_rfl
  apply triple_reflect lin
  apply rearrange row
  · unfold thirtyFive fifteen
    simp only [seven,five,three,twice]
    ac_rfl
  · simp only [seven,thirteen,five,four,three,twice]; ac_rfl

theorem known_row (s : Shannon H) (cube : Cube H X U)
    (i j k l : Dir) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : dx j k = l) (hkj : dx k j = l) (hlj : dx l j = k)
    (enum : ∀ a : Dir → K, a i + (a j + a (dx j i)) + (a k + a (dx k i)) +
      (a l + a (dx l i)) = total7 a) :
    fifteen (H X) ≤ five (total7 (entropyAt H X U)) + four (entropyAt H X U i) := by
  have h := fixed_direction s cube i j k l hi hj hk hl hij hik hil hjk hkj hlj
  rw [enum] at h
  exact h

/-- The conditional bound 35 H(X) ≤ 13 Σ_{v≠0} H(X+U_v).
With a the mean over seven nonzero directions this is 5 H(X) ≤ 13 a.
The direction sums and the coset enumeration are included in the proof. -/
theorem entropy_cube (s : Shannon H) (cube : Cube H X U)
    (lin : ∀ x y : K, x ≤ y ∨ y ≤ x) :
    thirtyFive (H X) ≤ thirteen (total7 (entropyAt H X U)) := by
  apply seven_rows lin
  · apply known_row s cube 1 2 4 6 <;> try decide
    intro a
    change a 1 + (a 2 + a 3) + (a 4 + a 5) + (a 6 + a 7) = total7 a
    unfold total7
    ac_rfl
  · apply known_row s cube 2 1 4 5 <;> try decide
    intro a
    change a 2 + (a 1 + a 3) + (a 4 + a 6) + (a 5 + a 7) = total7 a
    unfold total7
    ac_rfl
  · apply known_row s cube 3 1 4 5 <;> try decide
    intro a
    change a 3 + (a 1 + a 2) + (a 4 + a 7) + (a 5 + a 6) = total7 a
    unfold total7
    ac_rfl
  · apply known_row s cube 4 1 2 3 <;> try decide
    intro a
    change a 4 + (a 1 + a 5) + (a 2 + a 6) + (a 3 + a 7) = total7 a
    unfold total7
    ac_rfl
  · apply known_row s cube 5 1 2 3 <;> try decide
    intro a
    change a 5 + (a 1 + a 4) + (a 2 + a 7) + (a 3 + a 6) = total7 a
    unfold total7
    ac_rfl
  · apply known_row s cube 6 1 2 3 <;> try decide
    intro a
    change a 6 + (a 1 + a 7) + (a 2 + a 4) + (a 3 + a 5) = total7 a
    unfold total7
    ac_rfl
  · apply known_row s cube 7 1 2 3 <;> try decide
    intro a
    change a 7 + (a 1 + a 6) + (a 2 + a 5) + (a 3 + a 4) = total7 a
    unfold total7
    ac_rfl

#print axioms fixed_direction
#print axioms entropy_cube

end CubeEntropy
