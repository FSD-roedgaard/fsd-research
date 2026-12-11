import Std

namespace BooleanCertificates

/-- Affine Boolean expressions. Addition is XOR, so constants permit translations. -/
inductive Aff (ι : Type) where
  | lit : Bool → Aff ι
  | wire : ι → Aff ι
  | add : Aff ι → Aff ι → Aff ι

def Aff.eval (x : ι → Bool) : Aff ι → Bool
  | .lit b => b
  | .wire i => x i
  | .add a b => xor (a.eval x) (b.eval x)

def Aff.subst (s : ι → Aff κ) : Aff ι → Aff κ
  | .lit b => .lit b
  | .wire i => s i
  | .add a b => .add (a.subst s) (b.subst s)

theorem eval_subst (f : Aff ι) (s : ι → Aff κ) (x : κ → Bool) :
    (f.subst s).eval x = f.eval (fun i => (s i).eval x) := by
  induction f with
  | lit => rfl
  | wire => rfl
  | add _ _ ha hb => simp [Aff.subst, Aff.eval, ha, hb]

/-- k AND gates and free affine wiring. Each new output can be reused
arbitrarily often by every later gate or the final affine readout. -/
def Net : Nat → Type → Type
  | 0, ι => Aff ι
  | k+1, ι => Aff ι × Aff ι × Net k (Option ι)

def extend (b : Bool) (x : ι → Bool) : Option ι → Bool
  | none => b
  | some i => x i

def run : (k : Nat) → {ι : Type} → Net k ι → (ι → Bool) → Bool
  | 0, _, out, x => out.eval x
  | k+1, _, (a, b, rest), x =>
      run k rest (extend ((a.eval x) && (b.eval x)) x)

/-- Fixing at most k+1 affine equations through any chosen assignment fixes
the output. The list may contain redundant or constant equations. -/
theorem affine_certificate (k : Nat) {ι : Type} (p : Net k ι) (z : ι → Bool) :
    ∃ es : List (Aff ι), es.length = k+1 ∧
      ∀ x, (∀ e ∈ es, e.eval x = e.eval z) → run k p x = run k p z := by
  induction k generalizing ι with
  | zero =>
    exact ⟨[p], rfl, fun x hx => hx p (by simp)⟩
  | succ k ih =>
    obtain ⟨a, b, rest⟩ := p
    let s : Option ι → Aff ι := fun
      | none => if a.eval z then b else .lit false
      | some i => .wire i
    have wire_eq (x : ι → Bool) (h : a.eval x = a.eval z) :
        extend ((a.eval x) && (b.eval x)) x = fun i => (s i).eval x := by
      funext i
      cases i with
      | none => cases hz : a.eval z <;> simp [s, extend, Aff.eval, h, hz]
      | some => rfl
    obtain ⟨es, hlen, hfix⟩ := ih rest (fun i => (s i).eval z)
    refine ⟨a :: es.map (Aff.subst s), ?_, ?_⟩
    · simp [hlen]
    · intro x hx
      have ha := hx a (by simp)
      change run k rest (extend _ x) = run k rest (extend _ z)
      rw [wire_eq x ha, wire_eq z rfl]
      apply hfix
      intro e he
      simpa only [eval_subst] using hx (e.subst s) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))

/-- none labels the zero vector; some i labels the unit vector at i. -/
def point [DecidableEq ι] (a : Option ι) (j : ι) : Bool := decide (a = some j)

private theorem others_zero [DecidableEq ι] (i : ι) (u : Option ι)
    (hu : some i ≠ u) : point u i = false := by
  simp [point, Ne.symm hu]

/-- No four distinct points of weight at most one can form a parallelogram
over F₂. One coordinate suffices to detect the failure of the plane identity. -/
theorem no_plane [DecidableEq ι] (a b c d : Option ι)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ j, xor (xor (point a j) (point b j)) (point c j) ≠ point d j := by
  cases a with
  | some i =>
    exact ⟨i, by rw [others_zero i b hab, others_zero i c hac, others_zero i d had]; simp [point]⟩
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some i =>
      exact ⟨i, by rw [others_zero i c hbc, others_zero i d hbd]; simp [point]⟩

#print axioms affine_certificate
#print axioms no_plane
end BooleanCertificates
