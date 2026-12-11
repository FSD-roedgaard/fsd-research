import C01

namespace C03DomainHelper
open C01

/-- The raw wires available on X are precisely restrictions of affine forms.
Taking X to be a subset and π its inclusion models any promised raw domain. -/
def RawOn {X : Type} {n} (π : X → Cube n) (f : Wire X) : Prop :=
  ∃ a, Aff n a ∧ pull π a = f

/-- No nonempty promise-domain cell cut by k affine tests supports a raw affine answer. -/
def HardOn {X : Type} {n} (π : X → Cube n) (k : Nat) (q : Wire X) : Prop :=
  ∀ x₀ : X, ∀ ds : List (Wire (Cube n)), ds.length ≤ k → (∀ t ∈ ds, Aff n t) →
    ∀ a, Aff n a → ¬ ∀ x, Cell (π x₀) ds (π x) → q x = a (π x)

theorem remove_helper_on_domain {X : Type} {n k} (π : X → Cube n) (h q : Wire X)
    (hard : HardOn π k q) (online : Can (withCache (RawOn π) [h]) k q) :
    ∃ f, Can (Aff n) k f ∧ pull π f = bx h q := by
  let graphOn : X → Cube (n+1) := fun x => (h x,π x)
  obtain ⟨T, r, htq⟩ := online
  have initial : ∀ w, withCache (RawOn π) [h] w →
      ∃ v, Aff (n+1) v ∧ pull graphOn v = w := by
    rintro w (⟨a,ha,rfl⟩ | ⟨_,⟨a,ha,rfl⟩,rfl⟩)
    · exact ⟨pull Prod.snd a, ⟨false,a,ha,by intro b x; simp [pull]⟩,rfl⟩
    · refine ⟨fun y => y.1 ^^ a y.2, ⟨true,a,ha,by intro b x; simp⟩,?_⟩
      funext x; exact Bool.xor_comm _ _
  obtain ⟨U,ru,up⟩ := runLift r graphOn initial
  obtain ⟨F,hF,graphEq⟩ := up q htq
  let plug : Cube n → Cube (n+1) := fun x => (false,x)
  have raw : Can (Aff n) k (pull plug F) := canPull ⟨U,ru,hF⟩ plug (by
    rintro a ⟨b,g,hg,rep⟩
    have eq : pull plug a = g := by funext x; change a (false,x) = _; simp [rep]
    rwa [eq])
  refine ⟨pull plug F,raw,?_⟩
  funext x₀
  obtain ⟨ds,hlen,ha,rs⟩ := localRun ru (π x₀) [] (by
    rintro f ⟨b,g,hg,ef⟩
    exact ⟨b,g,hg,fun x _ z => ef z x⟩) (by simp)
  obtain ⟨b,g,hg,eqn⟩ := rs F hF
  have ge (x : X) : F (h x,π x) = q x := congrFun graphEq x
  cases b with
  | false =>
    exfalso
    apply hard x₀ ds (by simpa using hlen.le) ha g hg
    intro x hx
    rw [← ge,eqn _ hx]
    simp
  | true =>
    have self : Cell (π x₀) ds (π x₀) := fun _ _ => rfl
    change F (false,π x₀) = (h x₀ ^^ q x₀)
    rw [← ge,eqn _ self false,eqn _ self (h x₀)]
    cases h x₀ <;> cases g (π x₀) <;> decide

def HardOne {X : Type} {n} (π : X → Cube n) (q : Wire X) : Prop :=
  ∀ x₀ : X, ∀ t, Aff n t → ∀ a, Aff n a →
    ¬ ∀ x, t (π x) = t (π x₀) → q x = a (π x)

theorem hard_one_cells {X : Type} {n} {π : X → Cube n} {q : Wire X}
    (hard : HardOne π q) : HardOn π 1 q := by
  intro x₀ ds len affs a ha same
  cases ds with
  | nil =>
    apply hard x₀ zero (affClosed n).nil a ha
    exact fun x _ => same x (by simp [Cell])
  | cons t ts =>
    have nil : ts = [] := List.length_eq_zero_iff.mp (by change ts.length + 1 ≤ 1 at len; omega)
    subst ts
    apply hard x₀ t (affs t (by simp)) a ha
    exact fun x hx => same x (by simpa [Cell] using hx)

theorem one_helper_raw_residual {X : Type} {n} (π : X → Cube n) (h q : Wire X)
    (hard : HardOne π q) (online : Can (withCache (RawOn π) [h]) 1 q) :
    ∃ a b r, Aff n a ∧ Aff n b ∧ Aff n r ∧
      ∀ x, (h x ^^ q x) = (r (π x) ^^ (a (π x) && b (π x))) := by
  obtain ⟨f,hf,eqn⟩ := remove_helper_on_domain π h q (hard_one_cells hard) online
  rcases (one_gate_form (affClosed n) f).mp hf with ha | ⟨a,b,r,ha,hb,hr,rfl⟩
  · refine ⟨zero,zero,f,(affClosed n).nil,(affClosed n).nil,ha,?_⟩
    intro x; simpa [zero,pull,bx] using (congrFun eqn x).symm
  · exact ⟨a,b,r,ha,hb,hr,fun x => (congrFun eqn x).symm⟩

theorem hard_pair_residuals {X : Type} {n} (π : X → Cube n) (h f g : Wire X)
    (hf : HardOne π f) (hg : HardOne π g)
    (cf : Can (withCache (RawOn π) [h]) 1 f)
    (cg : Can (withCache (RawOn π) [h]) 1 g) :
    ∃ u v, Can (Aff n) 1 u ∧ Can (Aff n) 1 v ∧
      pull π (bx u v) = bx f g := by
  obtain ⟨u,cu,eu⟩ := remove_helper_on_domain π h f (hard_one_cells hf) cf
  obtain ⟨v,cv,ev⟩ := remove_helper_on_domain π h g (hard_one_cells hg) cg
  refine ⟨u,v,cu,cv,?_⟩
  change bx (pull π u) (pull π v) = _
  rw [eu,ev,exchange,bx_self,bx_zero]

#print axioms remove_helper_on_domain
#print axioms hard_one_cells
#print axioms one_helper_raw_residual
#print axioms hard_pair_residuals
end C03DomainHelper
