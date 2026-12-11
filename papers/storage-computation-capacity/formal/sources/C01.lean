import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic

/-! Delayed queries with an unrestricted final-XOR menu.
    This formalization uses a signed expansion of AND in place of splitting
    affine leaves. Each step of Run appends a wire and preserves old wires. -/
namespace C01
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n
abbrev Wire (X : Type) := X → Bool
def bx {X} (f g : Wire X) : Wire X := fun x => f x ^^ g x
def ba {X} (f g : Wire X) : Wire X := fun x => f x && g x
def zero {X} : Wire X := fun _ => false
theorem bx_zero {X} (f : Wire X) : bx zero f = f := by funext x; simp [bx,zero]
theorem bx_self {X} (f : Wire X) : bx f f = zero := by funext x; simp [bx,zero]
theorem bx_comm {X} (f g : Wire X) : bx f g = bx g f := by funext x; exact Bool.xor_comm _ _
theorem bx_assoc {X} (f g h : Wire X) : bx (bx f g) h = bx f (bx g h) := by
  funext x; exact Bool.xor_assoc _ _ _
theorem exchange {X} (a b c d : Wire X) : bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  funext x; simp only [bx]; cases a x <;> cases b x <;> cases c x <;> cases d x <;> rfl
def sgn (b : Bool) : ℤ := if b then -1 else 1
def total : (n : Nat) → (Cube n → ℤ) → ℤ
  | 0, h => h ()
  | n+1, h => total n (fun x => h (false,x)) + total n (fun x => h (true,x))
theorem total_congr {n} {f g : Cube n → ℤ} (h : ∀ x, f x = g x) : total n f = total n g := by rw [funext h]
theorem total_add {n} (f g : Cube n → ℤ) : total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; ring
theorem total_smul {n} (a : ℤ) (f : Cube n → ℤ) : total n (fun x => a*f x) = a*total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; ring
def bias {n} (f : Wire (Cube n)) := total n (fun x => sgn (f x))

/-- An affine form written as a constant and a subset of the raw coordinates. -/
def Aff : (n : Nat) → Wire (Cube n) → Prop
  | 0, _ => True
  | n+1, f => ∃ b : Bool, ∃ g : Wire (Cube n), Aff n g ∧
      ∀ (h : Bool) (x : Cube n), f (h,x) = ((b && h) ^^ g x)
structure Closed {X} (S : Wire X → Prop) : Prop where
  nil : S zero
  xor : ∀ {f g}, S f → S g → S (bx f g)
theorem affClosed (n) : Closed (Aff n) := by
  induction n with
  | zero => exact ⟨trivial, fun _ _ => trivial⟩
  | succ n ih =>
    constructor
    · exact ⟨false, zero, ih.nil, by intro h x; rfl⟩
    · rintro f g ⟨b,u,hu,hf⟩ ⟨c,v,hv,hg⟩
      refine ⟨b ^^ c, bx u v, ih.xor hu hv, ?_⟩
      intro h x
      simp only [bx, hf, hg]
      cases b <;> cases c <;> cases h <;> cases u x <;> cases v x <;> rfl
theorem affBias {n} {f : Wire (Cube n)} (hf : Aff n f) : (2:ℤ)^n ∣ bias f := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨b,g,hg,eqn⟩ := hf
    obtain ⟨u,hu⟩ := ih hg
    change _ ∣ total n (fun x => sgn (f (false,x))) + total n (fun x => sgn (f (true,x)))
    cases b with
    | false =>
      simp only [eqn, Bool.false_and, Bool.false_xor]
      refine ⟨u, ?_⟩
      change bias g + bias g = _
      rw [hu, pow_succ]; ring
    | true =>
      have hn : (fun x => sgn (f (true,x))) = fun x => (-1:ℤ) * sgn (g x) := by
        funext x; rw [eqn]; cases g x <;> decide
      rw [hn, total_smul]
      simp [eqn]

def adjoin {X} (S : Wire X → Prop) (w : Wire X) (f : Wire X) : Prop :=
  S f ∨ ∃ g, S g ∧ f = bx g w
theorem adjoinClosed {X} {S : Wire X → Prop} (cs : Closed S) (w) : Closed (adjoin S w) := by
  refine ⟨Or.inl cs.nil, ?_⟩
  rintro f g (hf | ⟨u,hu,rfl⟩) (hg | ⟨v,hv,rfl⟩)
  · exact Or.inl (cs.xor hf hg)
  · exact Or.inr ⟨_, cs.xor hf hv, (bx_assoc ..).symm⟩
  · refine Or.inr ⟨bx u g, cs.xor hu hg, ?_⟩
    rw [bx_assoc, bx_comm w g, ← bx_assoc]
  · rw [exchange, bx_self, bx_comm _ zero, bx_zero]
    exact Or.inl (cs.xor hu hv)

/-- Free affine operations and unlimited fanout, with one new binary AND per step. -/
inductive Run {X} : (Wire X → Prop) → Nat → (Wire X → Prop) → Prop
  | nil (S) : Run S 0 S
  | next {S T k} {a b : Wire X} : S a → S b → Run (adjoin S (ba a b)) k T → Run S (k+1) T
def Can {X} (S : Wire X → Prop) (k : Nat) (f : Wire X) := ∃ T, Run S k T ∧ T f
theorem runClosed {X} {S T : Wire X → Prop} {k} (r : Run S k T) (c : Closed S) : Closed T := by
  induction r with
  | nil => exact c
  | next _ _ _ ih => exact ih (adjoinClosed c _)
theorem carry {X} {S T : Wire X → Prop} {k} (r : Run S k T) {f} (h : S f) : T f := by
  induction r with
  | nil => exact h
  | next _ _ _ ih => exact ih (Or.inl h)
theorem runSim {X} {S T : Wire X → Prop} {k} (r : Run S k T)
    {U : Wire X → Prop} (h : ∀ f, S f → U f) : ∃ V, Run U k V ∧ ∀ f, T f → V f := by
  induction r generalizing U with
  | nil => exact ⟨U, Run.nil U, h⟩
  | @next S T k a b ha hb rr ih =>
    have mono : ∀ f, adjoin S (ba a b) f → adjoin U (ba a b) f := by
      rintro f (hf | ⟨g,hg,rfl⟩)
      · exact Or.inl (h _ hf)
      · exact Or.inr ⟨_,h _ hg,rfl⟩
    obtain ⟨V,rv,sub⟩ := ih mono
    exact ⟨V, Run.next (h _ ha) (h _ hb) rv, sub⟩
theorem runAppend {X} {S T U : Wire X → Prop} {k l} (r : Run S k T) (q : Run T l U) :
    Run S (k+l) U := by
  induction r with
  | nil => simpa using q
  | next ha hb _ ih => simpa [Nat.succ_add] using Run.next ha hb (ih q)
theorem canXor {X} {S : Wire X → Prop} (cs : Closed S) {f g k l}
    (hf : Can S k f) (hg : Can S l g) : Can S (k+l) (bx f g) := by
  obtain ⟨T,r,tf⟩ := hf
  obtain ⟨U,q,ug⟩ := hg
  obtain ⟨V,tv,uv⟩ := runSim q (fun _ hf => carry r hf)
  exact ⟨V,runAppend r tv,(runClosed tv (runClosed r cs)).xor (carry tv tf) (uv _ ug)⟩
theorem canZero {X} {S : Wire X → Prop} (c : Closed S) : Can S 0 zero := ⟨S,Run.nil _,c.nil⟩

/-- Exact signed interpolation identity for adjoining a single AND. -/
theorem gateBias {n} (g a b : Wire (Cube n)) :
    2*bias (bx g (ba a b)) = bias g + bias (bx g a) + bias (bx g b) + (-1)*bias (bx (bx g a) b) := by
  unfold bias
  rw [← total_smul, ← total_smul, ← total_add, ← total_add, ← total_add]
  apply total_congr
  intro x
  simp only [bx,ba]
  cases g x <;> cases a x <;> cases b x <;> decide
theorem halve {j : Nat} {v : ℤ} (h : (2:ℤ)^(j+1) ∣ 2*v) : (2:ℤ)^j ∣ v := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u, ?_⟩
  rw [pow_succ] at hu
  nlinarith only [hu]
theorem granStep {n j} {S : Wire (Cube n) → Prop} (c : Closed S)
    (h : ∀ f, S f → (2:ℤ)^(j+1) ∣ bias f) {a b} (ha : S a) (hb : S b)
    (f) (hf : adjoin S (ba a b) f) : (2:ℤ)^j ∣ bias f := by
  rcases hf with hs | ⟨g,hg,rfl⟩
  · exact dvd_trans (pow_dvd_pow _ (by omega : j ≤ j+1)) (h _ hs)
  · apply halve
    rw [gateBias]
    exact Int.dvd_add (Int.dvd_add (Int.dvd_add (h _ hg) (h _ (c.xor hg ha))) (h _ (c.xor hg hb)))
      (dvd_mul_of_dvd_right (h _ (c.xor (c.xor hg ha) hb)) _)
theorem runGran {n k} {S T : Wire (Cube n) → Prop} (r : Run S k T)
    (j : Nat) (c : Closed S) (h : ∀ f, S f → (2:ℤ)^(j+k) ∣ bias f) :
    ∀ f, T f → (2:ℤ)^j ∣ bias f := by
  induction r generalizing j with
  | nil => simpa using h
  | @next S T k a b ha hb rr ih =>
    exact ih j (adjoinClosed c _) (granStep c (by simpa [Nat.add_assoc] using h) ha hb)
theorem circuit_divisibility {n k j} {f : Wire (Cube n)} (hf : Can (Aff n) k f) (hk : j+k ≤ n) :
    (2:ℤ)^j ∣ bias f := by
  obtain ⟨T,r,tf⟩ := hf
  exact runGran r j (affClosed n) (fun _ h => dvd_trans (pow_dvd_pow _ hk) (affBias h)) _ tf
#print axioms circuit_divisibility

/-- A feature family carrying an upper gate budget for each coordinate. -/
inductive Family (X : Type) : Nat → Type
  | nil : Family X 0
  | cons {m} (g : Wire X) (w : Nat) (tail : Family X m) : Family X (m+1)
def query {X} : {m : Nat} → Family X m → Cube m → Wire X
  | _, .nil, _ => zero
  | _, .cons g _ tail, (b,t) => if b then bx g (query tail t) else query tail t
def fiber {X} : {m : Nat} → Family X m → Cube m → X → Bool
  | _, .nil, _, _ => true
  | _, .cons g _ tail, (b,t), x => (g x == b) && fiber tail t x
def weight {X} : {m : Nat} → Family X m → Nat
  | _, .nil => 0
  | _, .cons _ w tail => w + weight tail
def dist {X} : {m : Nat} → Family X m → Cube m → Cube m → Nat
  | _, .nil, _, _ => 0
  | _, .cons _ w tail, (a,s), (b,t) => (if a == b then 0 else w) + dist tail s t
def opp : (m : Nat) → Cube m → Cube m
  | 0, _ => ()
  | m+1, (b,t) => (!b, opp m t)
theorem partition {X m} (F : Family X m) (c t : Cube m) :
    dist F c t + dist F c (opp m t) = weight F := by
  induction F with
  | nil => rfl
  | cons g w f ih =>
    obtain ⟨a,s⟩ := c
    obtain ⟨b,t⟩ := t
    have ht := ih s t
    cases a <;> cases b <;> simp [dist,opp,weight] <;> omega

theorem total_even {n} (f g : Cube n → ℤ) (h : ∀ x, (2:ℤ) ∣ f x - g x) :
    (2:ℤ) ∣ total n f - total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    have hf := ih _ _ (fun x => h (false,x))
    have ht := ih _ _ (fun x => h (true,x))
    simp only [total]
    omega
def signedFiber {n m} (F : Family (Cube n) m) (e : Cube m) (h : Cube n → ℤ) :=
  total n (fun x => if fiber F e x then h x else 0)
def walsh {n m} (F : Family (Cube n) m) (t : Cube m) (h : Cube n → ℤ) :=
  total n (fun x => h x * sgn (query F t x))

/-- Integer butterfly elimination: each coordinate projection consumes one
    factor of two, even with an arbitrary integer weight on each raw input. -/
theorem walsh_fiber {n m} (F : Family (Cube n) m) (e : Cube m) (v : Nat)
    (h : Cube n → ℤ) (hw : ∀ t, (2:ℤ)^(v+m) ∣ walsh F t h) :
    (2:ℤ)^v ∣ signedFiber F e h := by
  induction F generalizing h with
  | nil =>
    simpa [signedFiber,fiber,walsh,query,zero,sgn] using hw ()
  | @cons m g w F ih =>
    obtain ⟨b,e⟩ := e
    let hf := fun x => if g x == b then h x else 0
    have step (t : Cube m) : (2:ℤ)^(v+m) ∣ walsh F t hf := by
      apply halve
      have eqn : 2*walsh F t hf = walsh (.cons g w F) (false,t) h +
          (if b then (-1:ℤ) else 1)*walsh (.cons g w F) (true,t) h := by
        unfold walsh
        rw [← total_smul, ← total_smul, ← total_add]
        apply total_congr
        intro x
        simp only [query, Bool.false_eq_true, ↓reduceIte, bx,hf]
        cases b <;> cases g x <;> cases query F t x <;> simp [sgn] <;> ring
      rw [eqn]
      exact Int.dvd_add (hw (false,t)) (dvd_mul_of_dvd_right (hw (true,t)) _)
    have tail := ih e hf step
    suffices eqn : signedFiber (.cons g w F) (b,e) h = signedFiber F e hf by rw [eqn]; exact tail
    apply total_congr
    intro x
    cases b <;> cases hg : g x <;> cases ht : fiber F e x <;> simp [fiber,hg,ht,hf]

theorem signed_odd {n m} (F : Family (Cube n) m) (e : Cube m)
    (odd : ¬ (2:ℤ) ∣ signedFiber F e (fun _ => 1)) (p : Wire (Cube n)) :
    ¬ (2:ℤ) ∣ signedFiber F e (fun x => sgn (p x)) := by
  have parity := total_even (fun x => if fiber F e x then sgn (p x) else 0)
    (fun x => if fiber F e x then 1 else 0) (by
      intro x; dsimp only; cases fiber F e x <;> cases p x <;> decide)
  intro even
  apply odd
  unfold signedFiber at even ⊢
  obtain ⟨a,ha⟩ := even
  obtain ⟨b,hb⟩ := parity
  refine ⟨a-b, ?_⟩
  dsimp only at ha hb ⊢
  nlinarith only [ha,hb]
theorem hard_mask {n m} (F : Family (Cube n) m) (e : Cube m)
    (odd : ¬ (2:ℤ) ∣ signedFiber F e (fun _ => 1)) (p : Wire (Cube n)) :
    ∃ t, ∀ k, Can (Aff n) k (bx p (query F t)) → n ≤ m+k := by
  by_contra! hn
  apply signed_odd F e odd p
  have fibers := walsh_fiber F e 1 (fun x => sgn (p x)) (by
    intro t
    obtain ⟨k,hk,lt⟩ := hn t
    have hg := circuit_divisibility (j:=1+m) hk (by omega)
    have eqn : bias (bx p (query F t)) = walsh F t (fun x => sgn (p x)) := by
      apply total_congr
      intro x
      simp only [bx]; cases p x <;> cases query F t x <;> decide
    exact eqn ▸ hg)
  simpa using fibers

/-- Each listed weight has an explicit circuit with that many gates. Dummy
    gates can pad any upper bound. No direct-sum lower bound is assumed. -/
def Certified {n} : {m : Nat} → Family (Cube n) m → Prop
  | _, .nil => True
  | _, .cons g w tail => Can (Aff n) w g ∧ Certified tail
theorem repair {n m} (F : Family (Cube n) m) (hc : Certified F) (c t : Cube m) :
    Can (Aff n) (dist F c t) (bx (query F c) (query F t)) := by
  induction F with
  | nil => simp only [query,bx_self,dist]; exact canZero (affClosed _)
  | @cons m g w F ih =>
    obtain ⟨a,s⟩ := c
    obtain ⟨b,t⟩ := t
    have rc := ih hc.2 s t
    have addg := canXor (affClosed _) hc.1 rc
    cases a <;> cases b <;> simp [dist,query]
    · exact rc
    · rw [← bx_assoc, bx_comm _ g, bx_assoc]; exact addg
    · rw [bx_assoc]; exact addg
    · rw [exchange,bx_self,bx_zero]; exact rc

/-- The arbitrary Boolean-function converse, including the slack for overlap.
    All quantifiers include the semantic straight-line programs used above. -/
theorem arbitrary_cache_converse {n m} (F : Family (Cube n) m) (hc : Certified F)
    (e : Cube m) (odd : ¬ (2:ℤ) ∣ signedFiber F e (fun _ => 1)) (p : Wire (Cube n)) :
    ∃ d : Cube m, ∀ c k, Can (Aff n) k (bx p (query F c)) →
       dist F c d + n ≤ k + weight F + m := by
  obtain ⟨t,hard⟩ := hard_mask F e odd p
  refine ⟨opp m t, ?_⟩
  intro c k run
  have rr := canXor (affClosed _) run (repair F hc c t)
  have same : bx (bx p (query F c)) (bx (query F c) (query F t)) = bx p (query F t) := by
    funext x; simp only [bx]; cases p x <;> cases query F c x <;> cases query F t x <;> rfl
  rw [same] at rr
  have lim := hard _ rr
  have part := partition F c t
  omega

/-- For any allowed mask subset and any menu size, equivalence holds at
    each radius; this entails equality of the optimal worst-case radii. -/
theorem covering_iff {n m} (F : Family (Cube n) m) (hc : Certified F)
    (e : Cube m) (odd : ¬ (2:ℤ) ∣ signedFiber F e (fun _ => 1))
    (tight : weight F + m = n) (allowed : Cube m → Prop) (K R : Nat) :
    (∃ cache : Fin K → Wire (Cube n), ∀ c, allowed c → ∃ i k, k ≤ R ∧
      Can (Aff n) k (bx (cache i) (query F c))) ↔
    (∃ center : Fin K → Cube m, ∀ c, allowed c → ∃ i, dist F c (center i) ≤ R) := by
  constructor
  · rintro ⟨cache, cover⟩
    choose center bound using fun i => arbitrary_cache_converse F hc e odd (cache i)
    refine ⟨center, ?_⟩
    intro c h
    obtain ⟨i,k,hk,run⟩ := cover c h
    have hh := bound i c k run
    exact ⟨i, by omega⟩
  · rintro ⟨center,cover⟩
    refine ⟨fun i => query F (center i), ?_⟩
    intro c h
    obtain ⟨i, bound⟩ := cover c h
    have rr := repair F hc c (center i)
    rw [bx_comm] at rr
    exact ⟨i, _, bound, rr⟩
#print axioms walsh_fiber
#print axioms arbitrary_cache_converse
#print axioms covering_iff

/-! Explicit realization for disjoint, arbitrarily wide conjunctions. -/
def pull {X Y} (σ : Y → X) (f : Wire X) : Wire Y := fun y => f (σ y)
theorem runPull {X Y} {S T : Wire X → Prop} {k} (r : Run S k T) (σ : Y → X)
    {U : Wire Y → Prop} (h : ∀ f, S f → U (pull σ f)) :
    ∃ V, Run U k V ∧ ∀ f, T f → V (pull σ f) := by
  induction r generalizing U with
  | nil => exact ⟨U,.nil _,h⟩
  | @next S T k a b ha hb rr ih =>
    have hs : ∀ f, adjoin S (ba a b) f →
        adjoin U (ba (pull σ a) (pull σ b)) (pull σ f) := by
      rintro f (hf | ⟨g,hg,rfl⟩)
      · exact Or.inl (h _ hf)
      · exact Or.inr ⟨_,h _ hg,rfl⟩
    obtain ⟨V,rv,sub⟩ := ih hs
    exact ⟨V,.next (h _ ha) (h _ hb) rv,sub⟩
theorem canPull {X Y} {S : Wire X → Prop} {k f} (h : Can S k f) (σ : Y → X)
    {U : Wire Y → Prop} (hu : ∀ g, S g → U (pull σ g)) : Can U k (pull σ f) := by
  obtain ⟨T,r,tf⟩ := h
  obtain ⟨V,rv,sub⟩ := runPull r σ hu
  exact ⟨V,rv,sub _ tf⟩
theorem freshAnd {X} {S : Wire X → Prop} (cs : Closed S) {k f g}
    (hf : Can S k f) (hg : S g) : Can S (k+1) (ba g f) := by
  obtain ⟨T,rv,tf⟩ := hf
  let V := adjoin T (ba g f)
  have q : Run T 1 V := .next (carry rv hg) tf (.nil _)
  exact ⟨V,runAppend rv q,Or.inr ⟨zero,(runClosed rv cs).nil,(bx_zero _).symm⟩⟩
def drop (n : Nat) : (t : Nat) → Cube (n+t) → Cube n
  | 0, x => x
  | t+1, (_,x) => drop n t x
def product (n : Nat) : (t : Nat) → Wire (Cube (n+t))
  | 0, _ => true
  | t+1, (h,x) => h && product n t x
theorem headAff {n} : Aff (n+1) (fun x => x.1) := by
  refine ⟨true,zero,(affClosed n).nil,?_⟩
  intro h x; cases h <;> rfl
theorem skipAff {n t} (f : Wire (Cube n)) (h : Aff n f) : Aff (n+t) (pull (drop n t) f) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ⟨false,_,ih,by intro b y; simp [pull,drop]⟩
theorem productCan (n w) : Can (Aff (n+(w+1))) w (product n (w+1)) := by
  induction w with
  | zero =>
    refine ⟨_, .nil _, ?_⟩
    have eqn : product n 1 = fun x => x.1 := by funext x; obtain ⟨h,y⟩ := x; cases h <;> rfl
    rw [eqn]; exact headAff
  | succ w ih =>
    let σ : Cube (n+(w+1)+1) → Cube (n+(w+1)) := Prod.snd
    have h := canPull ih σ (U:=Aff (n+(w+1)+1)) (by
      intro g hg; exact ⟨false,g,hg,by intro b y; simp [pull,σ]⟩)
    exact freshAnd (affClosed _) h headAff

def mapFamily {X Y} (σ : Y → X) : {m : Nat} → Family X m → Family Y m
  | _, .nil => .nil
  | _, .cons g w F => .cons (pull σ g) w (mapFamily σ F)
theorem mapCert {a b m} (F : Family (Cube a) m) (hc : Certified F) (σ : Cube b → Cube a)
    (hs : ∀ f, Aff a f → Aff b (pull σ f)) : Certified (mapFamily σ F) := by
  induction F with
  | nil => trivial
  | cons g w F ih => exact ⟨canPull hc.1 σ hs, ih hc.2⟩
theorem mapWeight {X Y m} (σ : Y → X) (F : Family X m) : weight (mapFamily σ F) = weight F := by
  induction F with
  | nil => rfl
  | cons g w F ih => simp [mapFamily,weight,ih]
theorem mapFiber {X Y m} (σ : Y → X) (F : Family X m) (e : Cube m) (y : Y) :
    fiber (mapFamily σ F) e y = fiber F e (σ y) := by
  induction F with
  | nil => rfl
  | cons g w F ih => obtain ⟨b,t⟩ := e; simp [mapFamily,fiber,pull,ih]

/-- Width w+1 is represented by its offline repair budget w. -/
def raw : List Nat → Nat
  | [] => 0
  | w::ws => raw ws + (w+1)
def blocks : (ws : List Nat) → Family (Cube (raw ws)) ws.length
  | [] => .nil
  | w::ws => .cons (product (raw ws) (w+1)) w (mapFamily (drop (raw ws) (w+1)) (blocks ws))
theorem blocksCertified (ws) : Certified (blocks ws) := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨productCan _ _,mapCert _ ih _ skipAff⟩
theorem blocksTight (ws) : weight (blocks ws) + ws.length = raw ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [blocks,weight,mapWeight,List.length_cons,raw]; omega
def allTrue : (m : Nat) → Cube m
  | 0 => ()
  | m+1 => (true,allTrue m)
def every : (n : Nat) → Cube n → Bool
  | 0, _ => true
  | n+1, (h,x) => h && every n x
theorem splitEvery (n t) (x : Cube (n+t)) :
    every (n+t) x = (product n t x && every n (drop n t x)) := by
  induction t with
  | zero => simp [drop,product]
  | succ t ih => obtain ⟨b,u⟩ := x; simp [every,product,drop,ih,Bool.and_assoc]
theorem blocksFiber (ws) (x : Cube (raw ws)) : fiber (blocks ws) (allTrue _) x = every _ x := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change _ = every (raw ws + (w+1)) x
    rw [splitEvery (raw ws) (w+1)]
    simp [blocks,allTrue,fiber,mapFiber,ih]
theorem totalZero (n) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]
theorem uniqueEvery (n) : total n (fun x => if every n x then 1 else 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,every,totalZero,ih]
theorem blocksOdd (ws) : ¬ (2:ℤ) ∣ signedFiber (blocks ws) (allTrue _) (fun _ => 1) := by
  simp [signedFiber,blocksFiber,uniqueEvery]
theorem disjoint_menu_iff (ws : List Nat) (allowed : Cube ws.length → Prop) (K R : Nat) :
    (∃ cache : Fin K → Wire (Cube (raw ws)), ∀ c, allowed c → ∃ i k, k ≤ R ∧
      Can (Aff (raw ws)) k (bx (cache i) (query (blocks ws) c))) ↔
    (∃ center : Fin K → Cube ws.length, ∀ c, allowed c → ∃ i, dist (blocks ws) c (center i) ≤ R) :=
  covering_iff _ (blocksCertified ws) _ (blocksOdd ws) (blocksTight ws) allowed K R
#print axioms disjoint_menu_iff

/-! Unrestricted cache access. The cache span is the actual initial wire
    space. Its members enter either input of every fresh AND. -/
def withCache {X} (S : Wire X → Prop) : List (Wire X) → Wire X → Prop
  | [] => S
  | p::ps => adjoin (withCache S ps) p
def cacheParity {X} : (ps : List (Wire X)) → Cube ps.length → Wire X
  | [], _ => zero
  | p::ps, (b,t) => if b then bx (cacheParity ps t) p else cacheParity ps t
theorem cacheClosed {X} {S : Wire X → Prop} (c : Closed S) (ps) : Closed (withCache S ps) := by
  induction ps with
  | nil => exact c
  | cons p ps ih => exact adjoinClosed ih p
theorem span_iff {X} (S : Wire X → Prop) (ps : List (Wire X)) (f) :
    withCache S ps f ↔ ∃ a t, S a ∧ f = bx a (cacheParity ps t) := by
  induction ps generalizing f with
  | nil =>
    simp only [withCache,cacheParity]
    constructor
    · exact fun hf => ⟨f,(),hf,by rw [bx_comm,bx_zero]⟩
    · rintro ⟨a,_,ha,rfl⟩; rwa [bx_comm,bx_zero]
  | cons p ps ih =>
    constructor
    · rintro (hf | ⟨g,hg,rfl⟩)
      · obtain ⟨a,t,ha,h⟩ := (ih _).1 hf
        exact ⟨a,(false,t),ha,h⟩
      · obtain ⟨a,t,ha,rfl⟩ := (ih _).1 hg
        exact ⟨a,(true,t),ha,bx_assoc ..⟩
    · rintro ⟨a,⟨b,t⟩,ha,rfl⟩
      have h := (ih _).2 ⟨a,t,ha,rfl⟩
      cases b with
      | false => exact Or.inl h
      | true => exact Or.inr ⟨_,h,(bx_assoc ..).symm⟩
theorem zero_can {X} (S : Wire X → Prop) (f) : Can S 0 f ↔ S f := by
  constructor
  · rintro ⟨_,r,tf⟩; cases r; exact tf
  · exact fun h => ⟨_,.nil _,h⟩
theorem zero_cache_span {n J} (ps : List (Wire (Cube n))) (q : J → Wire (Cube n)) :
    (∀ j, Can (withCache (Aff n) ps) 0 (q j)) ↔
    (∀ j, ∃ a t, Aff n a ∧ q j = bx a (cacheParity ps t)) := by
  simp only [zero_can,span_iff]
theorem one_gate_form {X} {S : Wire X → Prop} (cs : Closed S) (f) :
    Can S 1 f ↔ S f ∨ ∃ a b r, S a ∧ S b ∧ S r ∧ f = bx r (ba a b) := by
  constructor
  · rintro ⟨T,run,tf⟩
    cases run with
    | next ha hb rr =>
      cases rr
      rcases tf with hf | ⟨r,hr,hf⟩
      · exact Or.inl hf
      · exact Or.inr ⟨_,_,r,ha,hb,hr,hf⟩
  · rintro (hf | ⟨a,b,r,ha,hb,hr,rfl⟩)
    · exact ⟨_,.next cs.nil cs.nil (.nil _),Or.inl hf⟩
    · exact ⟨_,.next ha hb (.nil _),Or.inr ⟨r,hr,rfl⟩⟩
theorem cacheSubset {X} {S T : Wire X → Prop} (ct : Closed T) (sub : ∀ f, S f → T f)
    (ps : List (Wire X)) (hp : ∀ p ∈ ps, T p) : ∀ f, withCache S ps f → T f := by
  induction ps with
  | nil => exact sub
  | cons p ps ih =>
    have tail := ih (fun u hu => hp u (by simp [hu]))
    rintro f (hf | ⟨g,hg,rfl⟩)
    · exact tail _ hf
    · exact ct.xor (tail _ hg) (hp p (by simp))

/-- Inline the joint offline circuit only once. Each online gate can mix
    the stored functions nonlinearly with the raw inputs. -/
theorem inline_cache {X} {S T : Wire X → Prop} (cs : Closed S) {P k}
    (offline : Run S P T) (ps : List (Wire X)) (hp : ∀ p ∈ ps, T p)
    {f} (online : Can (withCache S ps) k f) : Can S (P+k) f := by
  obtain ⟨U,on,uf⟩ := online
  obtain ⟨V,tv,uv⟩ := runSim on (cacheSubset (runClosed offline cs) (fun _ h => carry offline h) ps hp)
  exact ⟨V,runAppend offline tv,uv _ uf⟩
theorem nonlinear_offline_online_bound {n m P} {T} (F : Family (Cube n) m)
    (e : Cube m) (odd : ¬ (2:ℤ) ∣ signedFiber F e (fun _ => 1))
    (offline : Run (Aff n) P T) (ps : List (Wire (Cube n))) (hp : ∀ p ∈ ps, T p) :
    ∃ t, ∀ k, Can (withCache (Aff n) ps) k (query F t) → n ≤ m + (P+k) := by
  obtain ⟨t,hard⟩ := hard_mask F e odd zero
  refine ⟨t,?_⟩
  intro k online
  apply hard (P+k)
  rw [bx_zero]
  exact inline_cache (affClosed _) offline ps hp online
#print axioms zero_cache_span
#print axioms one_gate_form
#print axioms nonlinear_offline_online_bound

/-! One reusable nonlinear bit. Lift a circuit off the cache graph. On a
    raw affine cell, represent each wire as an affine raw form plus beta*z.
    Choose the next raw test to ensure the AND remains of this form. -/
theorem runLift {X Y} {S T : Wire X → Prop} {k} (r : Run S k T) (π : X → Y)
    {U : Wire Y → Prop} (h : ∀ f, S f → ∃ u, U u ∧ pull π u = f) :
    ∃ V, Run U k V ∧ ∀ f, T f → ∃ v, V v ∧ pull π v = f := by
  induction r generalizing U with
  | nil => exact ⟨U,.nil _,h⟩
  | @next S T k a b ha hb rr ih =>
    obtain ⟨A,hA,rfl⟩ := h _ ha
    obtain ⟨B,hB,rfl⟩ := h _ hb
    have hs : ∀ f, adjoin S (ba (pull π A) (pull π B)) f →
        ∃ u, adjoin U (ba A B) u ∧ pull π u = f := by
      rintro f (hf | ⟨g,hg,rfl⟩)
      · obtain ⟨G,hG,rfl⟩ := h _ hf
        exact ⟨G,Or.inl hG,rfl⟩
      · obtain ⟨G,hG,rfl⟩ := h _ hg
        exact ⟨bx G (ba A B),Or.inr ⟨G,hG,rfl⟩,rfl⟩
    obtain ⟨V,rv,sub⟩ := ih hs
    exact ⟨V,.next hA hB rv,sub⟩
def graph {n} (p : Wire (Cube n)) (x : Cube n) : Cube (n+1) := (p x,x)
theorem liftCache {n k} (p q : Wire (Cube n)) (on : Can (withCache (Aff n) [p]) k q) :
    ∃ F : Wire (Cube (n+1)), Can (Aff (n+1)) k F ∧ pull (graph p) F = q := by
  obtain ⟨T,r,tq⟩ := on
  have h : ∀f, withCache (Aff n) [p] f →
      ∃u, Aff (n+1) u ∧ pull (graph p) u = f := by
    rintro f (hf | ⟨g,hg,rfl⟩)
    · exact ⟨pull Prod.snd f,⟨false,f,hf,by intro b x; simp [pull]⟩,rfl⟩
    · refine ⟨fun y => y.1 ^^ g y.2,⟨true,g,hg,by intro b x; simp⟩,?_⟩
      funext x; exact Bool.xor_comm _ _
  obtain ⟨V,rV,hs⟩ := runLift r (graph p) h
  obtain ⟨F,hF,eqn⟩ := hs q tq
  exact ⟨F,⟨V,rV,hF⟩,eqn⟩
def Cell {n} (x0 : Cube n) (tests : List (Wire (Cube n))) (x : Cube n) : Prop :=
  ∀ t ∈ tests, t x = t x0
theorem cellTail {n x0 h ts x} (mem : @Cell n x0 (h::ts) x) : Cell x0 ts x :=
  fun t ht => mem t (by simp [ht])
theorem cellHead {n x0 h ts x} (mem : @Cell n x0 (h::ts) x) : h x = h x0 := mem h (by simp)
def Rep {n} (x0 : Cube n) (ts : List (Wire (Cube n))) (F : Wire (Cube (n+1))) : Prop :=
  ∃ b : Bool, ∃ g, Aff n g ∧ ∀ x, Cell x0 ts x → ∀ z : Bool,
    F (z,x) = ((b && z) ^^ g x)
theorem repClosed {n} (x0 : Cube n) (ts) : Closed (Rep x0 ts) := by
  constructor
  · exact ⟨false,zero,(affClosed n).nil,by intro x hx z; simp [zero]⟩
  · rintro f g ⟨a,u,hu,eu⟩ ⟨b,v,hv,ev⟩
    refine ⟨a ^^ b,bx u v,(affClosed n).xor hu hv,?_⟩
    intro x hx z
    simp only [bx,eu _ hx,ev _ hx]
    cases a <;> cases b <;> cases z <;> cases u x <;> cases v x <;> rfl
theorem repNarrow {n} {x0 : Cube n} {ts f} (u : Wire (Cube n)) (rep : Rep x0 ts f) :
    Rep x0 (u::ts) f := by
  obtain ⟨b,g,hg,eqn⟩ := rep
  exact ⟨b,g,hg,fun x hx => eqn x (cellTail hx)⟩
theorem repLocalEq {n} {x0 : Cube n} {ts f g}
    (h : ∀ x, Cell x0 ts x → ∀ z : Bool, f (z,x) = g (z,x)) (rg : Rep x0 ts g) : Rep x0 ts f := by
  obtain ⟨b,a,ha,eqn⟩ := rg
  exact ⟨b,a,ha,fun x hx z => (h x hx z).trans (eqn x hx z)⟩
theorem repAnd {n} {x0 : Cube n} {ts f g} (rf : Rep x0 ts f) (rg : Rep x0 ts g) :
    ∃ t, Aff n t ∧ Rep x0 (t::ts) (ba f g) := by
  obtain ⟨a,u,hu,eu⟩ := rf
  obtain ⟨b,v,hv,ev⟩ := rg
  let t := if a then (if b then bx u v else v) else u
  let w := if a then f else g
  let bit := if a && b then !t x0 else t x0
  have ht : Aff n t := by cases a <;> cases b <;> simp [t,hu,hv,(affClosed n).xor hu hv]
  have rw : Rep x0 (t::ts) w := by
    cases a with
    | false => exact repNarrow t ⟨b,v,hv,ev⟩
    | true => exact repNarrow t ⟨true,u,hu,eu⟩
  have req : ∀ x, Cell x0 (t::ts) x → ∀ z : Bool,
      ba f g (z,x) = (if bit then w else zero) (z,x) := by
    intro x hx z
    have hx0 : t x = t x0 := cellHead hx
    have ef := eu x (cellTail hx) z
    have eg := ev x (cellTail hx) z
    simp only [bit, ← hx0, w,t,bx,ba,zero]
    cases a <;> cases b <;> cases z <;> cases hxU : u x <;> cases hxV : v x <;>
      simp [bx,zero,hxU,hxV] at ef eg ⊢ <;> simp [ef,eg]
  refine ⟨t,ht,repLocalEq req ?_⟩
  cases hb : bit <;> simp only [hb,Bool.false_eq_true,↓reduceIte]
  · exact (repClosed x0 _).nil
  · exact rw
theorem localRun {n k} {S T : Wire (Cube (n+1)) → Prop} (r : Run S k T)
    (x0 : Cube n) (ts : List (Wire (Cube n))) (init : ∀ f, S f → Rep x0 ts f)
    (affs : ∀ t ∈ ts, Aff n t) :
    ∃ ds, ds.length = ts.length + k ∧ (∀ t ∈ ds, Aff n t) ∧ ∀ f, T f → Rep x0 ds f := by
  induction r generalizing ts with
  | nil => exact ⟨ts,rfl,affs,init⟩
  | @next S T k a b ha hb rr ih =>
    obtain ⟨t,ht,rg⟩ := repAnd (init _ ha) (init _ hb)
    have step : ∀ f, adjoin S (ba a b) f → Rep x0 (t::ts) f := by
      rintro f (hf | ⟨g,hg,rfl⟩)
      · exact repNarrow t (init _ hf)
      · exact (repClosed ..).xor (repNarrow t (init _ hg)) rg
    obtain ⟨ds,hd,fa,re⟩ := ih (t::ts) step (by
      intro u hu; simp only [List.mem_cons] at hu; rcases hu with rfl | hin
      · exact ht
      · exact affs _ hin)
    exact ⟨ds,by simp only [List.length_cons] at hd; omega,fa,re⟩

/-- No raw affine flat cut out by at most k affine tests and containing
    its designated point can support an affine restriction of q. -/
def NoFlat {n} (k : Nat) (q : Wire (Cube n)) : Prop :=
  ∀ x0 ds, ds.length ≤ k → (∀ t ∈ ds, Aff n t) → ∀ a, Aff n a →
    ¬ ∀ x, Cell x0 ds x → q x = a x
theorem one_bit_elimination {n k} (p q : Wire (Cube n))
    (nf : NoFlat k q) (on : Can (withCache (Aff n) [p]) k q) :
    Can (Aff n) k (bx p q) := by
  obtain ⟨F,runF,graphEq⟩ := liftCache p q on
  let plug (x : Cube n) : Cube (n+1) := (false,x)
  have plugCan := canPull runF plug (U:=Aff n) (by
    rintro f ⟨b,g,hg,eqn⟩
    have ep : pull plug f = g := by funext x; change f (false,x) = _; simp [eqn]
    rwa [ep])
  suffices equal : pull plug F = bx p q by rwa [← equal]
  obtain ⟨T,r,tf⟩ := runF
  funext x0
  obtain ⟨ds,hd,affs,all⟩ := localRun r x0 [] (by
    rintro f ⟨b,g,hg,ef⟩
    exact ⟨b,g,hg,fun x _ z => ef z x⟩) (by simp)
  obtain ⟨b,g,hg,ef⟩ := all F tf
  have ge (x : Cube n) : F (p x,x) = q x := congrFun graphEq x
  cases b with
  | false =>
    exfalso
    apply nf x0 ds (by simpa using hd.le) affs g hg
    intro x hx; rw [← ge, ef x hx]; simp
  | true =>
    have hx : Cell x0 ds x0 := fun _ _ => rfl
    have u := ef x0 hx false
    have v := ef x0 hx (p x0)
    change F (false,x0) = (p x0 ^^ q x0)
    rw [← ge, u]
    simp only [Bool.true_and, Bool.false_xor] at *
    rw [v]; cases p x0 <;> cases g x0 <;> rfl
#print axioms one_bit_elimination

/-! Fourier bounds on affine cells. Every test is centered at x0, so a
    redundant test is harmless. The positivity argument proves the required
    flat-size bound without assuming the tests are independent. -/
theorem sgnXor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by cases a <;> cases b <;> decide
def centered {n} (a : Wire (Cube n)) (x0 x : Cube n) := sgn (a x ^^ a x0)
def cut {n} (x0 : Cube n) : List (Wire (Cube n)) → Cube n → ℤ
  | [], _ => 1
  | t::ts, x => if t x == t x0 then cut x0 ts x else 0
def corr {n} (x0 : Cube n) (ts : List (Wire (Cube n))) (a : Wire (Cube n)) (h : Cube n → ℤ) :=
  total n (fun x => cut x0 ts x * h x * centered a x0 x)
theorem cutSplit {n} (x0 : Cube n) (t : Wire (Cube n)) (ts a h) :
    2*corr x0 (t::ts) a h = corr x0 ts a h + corr x0 ts (bx a t) h := by
  unfold corr
  rw [← total_smul, ← total_add]
  apply total_congr
  intro x
  simp only [cut,centered,bx]
  cases t x <;> cases t x0 <;> cases a x <;> cases a x0 <;> simp [sgn] <;> ring
theorem affCenterPos {n} (a : Wire (Cube n)) (ha : Aff n a) (x0 : Cube n) :
    0 ≤ total n (centered a x0) := by
  induction n with
  | zero => obtain ⟨⟩ := x0; simp [total,centered,sgn]
  | succ n ih =>
    obtain ⟨b,g,hg,ef⟩ := ha
    obtain ⟨c,u⟩ := x0
    cases b with
    | false =>
      simpa [total,centered,ef] using add_nonneg (ih g hg u) (ih g hg u)
    | true =>
      have oppS : (fun x => centered a (c,u) (true,x)) =
          fun x => (-1:ℤ) * centered a (c,u) (false,x) := by
        funext x; simp only [centered,ef]; cases c <;> cases g x <;> cases g u <;> decide
      simp only [total,oppS,total_smul]; omega
theorem affCellPos {n} (x0 : Cube n) (ts) (affs : ∀ t ∈ ts, Aff n t) (a) (ha : Aff n a) :
    0 ≤ corr x0 ts a (fun _ => 1) := by
  induction ts generalizing a with
  | nil => simpa [corr,cut] using affCenterPos a ha x0
  | cons t ts ih =>
    have tail : ∀ u ∈ ts, Aff n u := fun u hu => affs u (by simp [hu])
    have hp := ih tail a ha
    have hq := ih tail (bx a t) ((affClosed n).xor ha (affs _ (by simp)))
    have split := cutSplit x0 t ts a (fun _ => 1)
    omega
theorem totalOnes (n) : total n (fun _ => 1) = (2:ℤ)^n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,pow_succ]; ring
theorem flatSize {n} (x0 : Cube n) (ts) (affs : ∀ t ∈ ts, Aff n t) :
    (2:ℤ)^n ≤ 2^ts.length*corr x0 ts zero (fun _ => 1) := by
  induction ts with
  | nil => simp [corr,cut,centered,zero,sgn,totalOnes]
  | cons t ts ih =>
    have tail : ∀ u ∈ ts, Aff n u := fun u hu => affs u (by simp [hu])
    have pos := affCellPos x0 ts tail (bx zero t) ((affClosed n).xor (affClosed n).nil (affs _ (by simp)))
    have split := cutSplit x0 t ts zero (fun _ => 1)
    have step : corr x0 ts zero (fun _ => 1) ≤ 2*corr x0 (t::ts) zero (fun _ => 1) := by omega
    apply le_trans (ih tail)
    have scaled := mul_le_mul_of_nonneg_left step (by positivity : (0:ℤ) ≤ 2^ts.length)
    simpa [List.length_cons,pow_succ,mul_assoc] using scaled
theorem flatWalshBound {n} (x0 : Cube n) (h : Cube n → ℤ) (B : ℤ)
    (bound : ∀ a, Aff n a → |corr x0 [] a h| ≤ B)
    (ts) (affs : ∀ t ∈ ts, Aff n t) (a) (ha : Aff n a) : |corr x0 ts a h| ≤ B := by
  induction ts generalizing a with
  | nil => exact bound a ha
  | cons t ts ih =>
    have tail : ∀ u ∈ ts, Aff n u := fun u hu => affs u (by simp [hu])
    have hp := abs_le.mp (ih tail a ha)
    have hq := abs_le.mp (ih tail (bx a t) ((affClosed n).xor ha (affs _ (by simp))))
    have split := cutSplit x0 t ts a h
    apply abs_le.mpr
    constructor <;> omega
theorem cutNonzero {n} (x0 x : Cube n) (ts) (hn : cut x0 ts x ≠ 0) : Cell x0 ts x := by
  induction ts with
  | nil => intro t h; cases h
  | cons t ts ih =>
    by_cases ht : t x = t x0
    · have tail := ih (by simpa [cut,ht] using hn)
      intro u hu; rcases List.mem_cons.mp hu with rfl | h
      · exact ht
      · exact tail u h
    · simp [cut,ht] at hn
theorem affineAgreementSize {n} (x0 : Cube n) (q : Wire (Cube n)) (ds a)
    (agree : ∀ x, Cell x0 ds x → q x = a x) :
    corr x0 ds a (fun x => sgn (q x)) =
      sgn (a x0) * corr x0 ds zero (fun _ => 1) := by
  unfold corr
  rw [← total_smul]
  apply total_congr
  intro x
  by_cases hz : cut x0 ds x = 0
  · simp [hz]
  · dsimp only
    rw [agree x (cutNonzero x0 x ds hz)]
    simp only [centered,zero]; cases a x <;> cases a x0 <;> simp [sgn]
theorem spectralNoFlat {n k} (q : Wire (Cube n)) (B : ℤ)
    (bound : ∀ x0 a, Aff n a → |corr x0 [] a (fun x => sgn (q x))| ≤ B)
    (small : 2^k*B < (2:ℤ)^n) (posB : 0 ≤ B) : NoFlat k q := by
  intro x0 ds hd affs a ha agree
  have mag := flatWalshBound x0 _ B (bound x0) ds affs a ha
  rw [affineAgreementSize x0 q ds a agree] at mag
  have size := flatSize x0 ds affs
  have card := affCellPos x0 ds affs zero (affClosed n).nil
  have leB : corr x0 ds zero (fun _ => 1) ≤ B := by
    cases e : a x0 <;> simpa [sgn,e,abs_of_nonneg card] using mag
  have powle : (2:ℤ)^ds.length ≤ 2^k := pow_le_pow_right₀ (by decide) hd
  have upper := mul_le_mul leB powle (by positivity) posB
  rw [mul_comm (corr ..),mul_comm B] at upper
  omega

/-! Every mask on arbitrarily many disjoint pairs, including inactive pairs. -/
def pairN : Nat → Nat
  | 0 => 0
  | m+1 => pairN m + 2
def active : (m : Nat) → Cube m → Nat
  | 0, _ => 0
  | m+1, (b,t) => (if b then 1 else 0) + active m t
def gap : (m : Nat) → Cube m → Nat
  | 0, _ => 0
  | m+1, (b,t) => (if b then 1 else 2) + gap m t
def pairQ : (m : Nat) → Cube m → Wire (Cube (pairN m))
  | 0, _, _ => false
  | m+1,(b,t),(h,j,x) => (b && h && j) ^^ pairQ m t x
theorem pairCount (m) (t) : gap m t + active m t = pairN m := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨b,t⟩ := t; have ht := ih t; cases b <;> simp [gap,active,pairN] <;> omega

def factor (s A B h j : Bool) := sgn (((s && h && j) ^^ (A && h)) ^^ (B && j))
def gauss (s A B : Bool) := factor s A B false false + factor s A B false true +
      (factor s A B true false + factor s A B true true)
theorem gaussBound : ∀ s A B : Bool, |gauss s A B| ≤ (2:ℤ)^(if s then 1 else 2 : Nat) := by decide
theorem pairFourier (m) (t : Cube m) (a : Wire (Cube (pairN m))) (ha : Aff _ a) :
    |bias (bx (pairQ m t) a)| ≤ (2:ℤ)^(gap m t) := by
  induction m with
  | zero => change |sgn (false ^^ a ())| ≤ (2:ℤ)^0; cases a () <;> decide
  | succ m ih =>
    obtain ⟨s,t⟩ := t
    obtain ⟨A,g,hg,eqA⟩ := ha
    obtain ⟨B,r,hr,eqB⟩ := hg
    have slice (h j : Bool) :
        (fun x => sgn (bx (pairQ (m+1) (s,t)) a (h,j,x))) =
        fun x => factor s A B h j * sgn (bx (pairQ m t) r x) := by
      funext x; simp only [bx,pairQ,eqA,eqB,factor,sgnXor]; ring
    have productId : bias (bx (pairQ (m+1) (s,t)) a) = gauss s A B * bias (bx (pairQ m t) r) := by
      change (total (pairN m) _ + total (pairN m) _) + (total (pairN m) _ + total (pairN m) _) = _
      rw [slice,slice,slice,slice,total_smul,total_smul,total_smul,total_smul]
      unfold gauss bias; ring
    rw [productId,abs_mul]
    have bound := mul_le_mul (gaussBound s A B) (ih t r hr) (abs_nonneg _) (by positivity)
    simpa [gap,pow_add] using bound
theorem corrToBias {n} (x0 : Cube n) (q a : Wire (Cube n)) :
    corr x0 [] a (fun x => sgn (q x)) = sgn (a x0) * bias (bx q a) := by
  unfold corr bias
  rw [← total_smul]
  apply total_congr
  intro x; simp only [centered,bx,cut,sgnXor]; ring
theorem pairNoFlat (m) (t : Cube m) (k : Nat) (hard : k < active m t) : NoFlat k (pairQ m t) := by
  apply spectralNoFlat _ ((2:ℤ)^(gap m t))
  · intro x0 a ha
    have h := pairFourier m t a ha
    rw [corrToBias]
    cases ea : a x0 <;> simpa [sgn,ea] using h
  · rw [← pow_add]
    apply pow_lt_pow_right₀ (by decide)
    have p := pairCount m t
    omega
  · positivity
theorem pairCan (m) (t : Cube m) : Can (Aff (pairN m)) (active m t) (pairQ m t) := by
  induction m with
  | zero => exact canZero (affClosed _)
  | succ m ih =>
    obtain ⟨b,t⟩ := t
    have tail := canPull (ih t) (drop (pairN m) 2) (U:=Aff (pairN m+2)) skipAff
    cases b with
    | false =>
      have ep : pairQ (m+1) (false,t) = pull (drop (pairN m) 2) (pairQ m t) := by
        funext ⟨h,j,x⟩; simp [pairQ,drop,pull]
      rw [ep]; simpa [active,pairN] using tail
    | true =>
      have ep : pairQ (m+1) (true,t) = bx (product (pairN m) 2) (pull (drop (pairN m) 2) (pairQ m t)) := by
        funext ⟨h,j,x⟩; simp [pairQ,drop,pull,product,bx]
      rw [ep]; exact canXor (affClosed _) (productCan _ 1) tail
def Budget {X} (S : Wire X → Prop) (k : Nat) (f) := ∃ j, j ≤ k ∧ Can S j f
theorem freeShift {X} {S : Wire X → Prop} (cs : Closed S) {k q p} (oq : Can S k q) (hp : S p) :
    Can S k (bx p q) := by
  obtain ⟨T,r,tq⟩ := oq
  exact ⟨T,r,(runClosed r cs).xor (carry r hp) tq⟩
theorem ignoreCache {X} {S : Wire X → Prop} {p : Wire X} {k f} (h : Can S k f) :
    Can (adjoin S p) k f := by
  obtain ⟨T,r,tf⟩ := h
  obtain ⟨U,q,hq⟩ := runSim r (fun _ hf => @Or.inl _ _ hf : ∀ f, S f → adjoin S p f)
  exact ⟨U,q,hq _ tf⟩
theorem pair_single_cache_iff (m) (t : Cube m) (p : Wire (Cube (pairN m))) (k) :
    Budget (withCache (Aff _) [p]) k (pairQ m t) ↔
      active m t ≤ k ∨ Budget (Aff _) k (bx p (pairQ m t)) := by
  constructor
  · rintro ⟨j,le,run⟩
    by_cases h : active m t ≤ k
    · exact Or.inl h
    · exact Or.inr ⟨j,le,one_bit_elimination _ _ (pairNoFlat m t j (by omega)) run⟩
  · rintro (h | ⟨j,le,run⟩)
    · exact ⟨_,h,ignoreCache (pairCan m t)⟩
    · have cp : withCache (Aff _) [p] p := Or.inr ⟨zero,(affClosed _).nil,(bx_zero _).symm⟩
      have rp := freeShift (cacheClosed (affClosed _) [p]) (ignoreCache run) cp
      rw [← bx_assoc,bx_self,bx_zero] at rp
      exact ⟨j,le,rp⟩
#print axioms spectralNoFlat
#print axioms pairNoFlat
#print axioms pair_single_cache_iff

/-! Capped single-bit preprocessing. Link the pair recursion to the menu
    theorem, then solve the two-center covering problem including the origin. -/
def pairFam : (m : Nat) → Family (Cube (pairN m)) m
  | 0 => .nil
  | m+1 => .cons (product (pairN m) 2) 1 (mapFamily (drop (pairN m) 2) (pairFam m))
theorem mapQuery {X Y m} (σ : Y → X) (F : Family X m) (t) :
    query (mapFamily σ F) t = pull σ (query F t) := by
  induction F with
  | nil => rfl
  | cons g w F ih =>
    obtain ⟨b,t⟩ := t
    cases b <;> simp [query,mapFamily,ih,pull,bx]
    rfl
theorem pairFamQuery (m t) : query (pairFam m) t = pairQ m t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨b,t⟩ := t; funext ⟨h,j,x⟩
    cases b <;> simp [pairFam,query,mapQuery,ih,pairQ,product,drop,pull,bx]
theorem pairCert (m) : Certified (pairFam m) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨productCan _ 1,mapCert _ ih _ skipAff⟩
theorem pairWeight (m) : weight (pairFam m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pairFam,mapWeight,weight,ih,Nat.add_comm]
theorem pairSize (m) : pairN m = m+m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pairN,ih]; omega
theorem pairFiber (m) (x : Cube (pairN m)) : fiber (pairFam m) (allTrue m) x = every _ x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change _ = every (pairN m+2) x; rw [splitEvery (pairN m) 2]
    simp [pairFam,allTrue,fiber,mapFiber,ih]
theorem pairOdd (m) : ¬ (2:ℤ) ∣ signedFiber (pairFam m) (allTrue m) (fun _ => 1) := by
  simp [signedFiber,pairFiber,uniqueEvery]
def hamming : (m : Nat) → Cube m → Cube m → Nat
  | 0,_,_ => 0
  | m+1,(a,s),(b,t) => (if a == b then 0 else 1) + hamming m s t
theorem mapDist {X Y m} (σ : Y → X) (F : Family X m) (s t) :
    dist (mapFamily σ F) s t = dist F s t := by
  induction F with
  | nil => rfl
  | cons g w F ih => obtain ⟨a,s⟩ := s; obtain ⟨b,t⟩ := t; simp [mapFamily,dist,ih]
theorem pairDist (m s t) : dist (pairFam m) s t = hamming m s t := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨a,s⟩ := s; obtain ⟨b,t⟩ := t; simp [pairFam,mapDist,dist,ih,hamming]
def origin : (m : Nat) → Cube m
  | 0 => ()
  | m+1 => (false,origin m)
theorem originQ (m) : pairQ m (origin m) = zero := by
  induction m with
  | zero => rfl
  | succ m ih => funext ⟨a,b,x⟩; simp [origin,pairQ,ih,zero]
theorem originDist (m t) : hamming m (origin m) t = active m t := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨a,t⟩ := t; cases a <;> simp [hamming,origin,active,ih]
theorem dominatedPair {m} (p : Wire (Cube (pairN m))) :
    ∃ d, ∀ c j, Can (Aff (pairN m)) j (bx p (pairQ m c)) → hamming m c d ≤ j := by
  obtain ⟨d,h⟩ := arbitrary_cache_converse (pairFam m) (pairCert m) _ (pairOdd m) p
  refine ⟨d,?_⟩
  intro c j run
  rw [← pairFamQuery] at run
  have bound := h c j run
  rw [pairDist,pairWeight] at bound
  have sz := pairSize m
  omega
theorem activeLe (m t) : active m t ≤ m := by
  induction m with
  | zero => rfl
  | succ m ih => obtain ⟨b,t⟩ := t; have h := ih t; cases b <;> simp [active] <;> omega
theorem maskWeight (m s) (le : s ≤ m) : ∃ d, active m d = s := by
  induction m generalizing s with
  | zero => exact ⟨(),by change 0 = s; omega⟩
  | succ m ih =>
    cases s with
    | zero => obtain ⟨d,hd⟩ := ih 0 (by omega); exact ⟨(false,d),by simpa [active] using hd⟩
    | succ s => obtain ⟨d,hd⟩ := ih s (by omega); exact ⟨(true,d),by simp [active,hd,Nat.add_comm]⟩
theorem twoDistancesUpper (m) (c d : Cube m) :
    active m c + hamming m c d + active m d ≤ 2*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨a,c⟩ := c; obtain ⟨b,d⟩ := d; have h := ih c d
    cases a <;> cases b <;> simp [active,hamming] <;> omega
theorem balanceWitness (m) (d : Cube m) (j) (lj : j ≤ active m d) :
    ∃ c, active m c + active m d = m+j ∧ hamming m c d + j = m := by
  induction m generalizing j with
  | zero => exact ⟨(),by change 0+0 = 0+j ∧ 0+j = 0; change j ≤ 0 at lj; omega⟩
  | succ m ih =>
    obtain ⟨b,d⟩ := d
    cases b with
    | false =>
      obtain ⟨c,ha,hc⟩ := ih d j (by simpa [active] using lj)
      exact ⟨(true,c),by simp [active,hamming]; omega⟩
    | true =>
      cases j with
      | zero =>
        obtain ⟨c,ha,hc⟩ := ih d 0 (by omega)
        exact ⟨(false,c),by simp [active,hamming]; omega⟩
      | succ j =>
        obtain ⟨c,ha,hc⟩ := ih d j (by simp [active] at lj; omega)
        exact ⟨(true,c),by simp [active,hamming]; omega⟩

/-- Single-bit unrestricted optimum over all cache functions of offline cost
    at most P and all public masks. The displayed expression is the smallest
    feasible worst-case online budget K. -/
theorem capped_single_bit_optimum (m P K : Nat) :
    (∃ p : Wire (Cube (pairN m)), Budget (Aff (pairN m)) P p ∧
       ∀ t, Budget (withCache (Aff (pairN m)) [p]) K (pairQ m t)) ↔
    m - (min P m + 1)/2 ≤ K := by
  constructor
  · rintro ⟨p,⟨a,ha,off⟩,on⟩
    obtain ⟨d,bound⟩ := dominatedPair p
    have wd : active m d ≤ a := by
      have h := bound (origin m) a (by simpa [originQ,bx_comm p zero,bx_zero] using off)
      rwa [originDist] at h
    obtain ⟨c,wt,di⟩ := balanceWitness m d (active m d/2) (by omega)
    have mid := (pair_single_cache_iff m c p K).1 (on c)
    have lim := activeLe m d
    rcases mid with small | ⟨j,le,run⟩
    · omega
    · have h := bound c j run; omega
  · intro lim
    obtain ⟨d,wd⟩ := maskWeight m (min P m) (by omega)
    refine ⟨pairQ m d,⟨active m d,by omega,pairCan m d⟩,?_⟩
    intro c
    apply (pair_single_cache_iff m c (pairQ m d) K).2
    by_cases sm : active m c ≤ K
    · exact Or.inl sm
    · have h := twoDistancesUpper m c d
      have cb := activeLe m c
      have run := repair (pairFam m) (pairCert m) c d
      rw [pairDist,pairFamQuery,pairFamQuery,bx_comm] at run
      exact Or.inr ⟨_,by omega,run⟩
#print axioms capped_single_bit_optimum
end C01
