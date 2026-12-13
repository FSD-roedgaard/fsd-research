import Exact
import Quadratic

/- Exact AND count of the full class of graph-indexed cubic bent functions.
   All statements quantify over arbitrary fanout and unrestricted depth. -/
namespace C07Poly
open C07Elim Finset
open scoped Classical
variable {ι J : Type}

theorem auxiliary_lower [Fintype J] {P : Wire ι → Wire J}
    (sep : Essential P) {k T} (r : Run (Lift (Aff ι)) k T)
    (readout : Poly T 2 (fun x : Wire ι × Wire J => dot (P x.1) x.2)) :
    Fintype.card J ≤ k := by
  obtain ⟨t,d,W,S,H,eqn,size,rt,_,nilS,_,ans⟩ := restrict_run base_closed r
  let p := fun s : Wire J => fun x => dot (P x) s
  have mem (s) (hs : s ∈ S) : W (p s) := by
    have h := quadratic_diff (runClosed rt base_closed) (preserve rt (.const true)) nilS ans readout s hs
    have cancel (a b : Bool) : ((a ^^ b) ^^ a) = b := by cases a <;> cases b <;> rfl
    simpa only [(dot_linear _).xor,cancel] using h
  have a := independent_limit base_closed rt S p mem (fun i _ j _ e => sep i j e)
  have bound : 2^Fintype.card J ≤ (2:ℕ)^k := by
    rw [←size,←eqn,pow_add]; exact Nat.mul_le_mul_right _ a
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp bound

theorem cost_lower [Fintype ι] [Fintype J] {P : Wire ι → Wire J} (sep : Essential P)
    {k T} (r : Run (Lift (Aff (ι ⊕ J))) k T) (out : T (ip (core P))) :
    Fintype.card J + Fintype.card (ι ⊕ J) ≤ k := by
  obtain ⟨t,U,eqn,run,p⟩ := reduced r out
  rw [←eqn]
  exact Nat.add_le_add_right (auxiliary_lower sep run p) _

def Optimal [Fintype ι] (h : Wire (Wire ι)) (m : ℕ) : Prop :=
  (∃ T, Run (Lift (Aff ι)) m T ∧ T (ip h)) ∧
  ∀ k T, Run (Lift (Aff ι)) k T → T (ip h) → m ≤ k

/-- Every nonlinear coordinate with an independent class modulo affine forms
charges one gate, and cost is known exactly if P can be computed at that price. -/
theorem layer_exact [Fintype ι] [Fintype J] {P : Wire ι → Wire J} (sep : Essential P)
    {W} (r : Run (Aff ι) (Fintype.card J) W) (cc : Coords W P) :
    Optimal (core P) (Fintype.card J + Fintype.card (ι ⊕ J)) :=
  ⟨build_from_bank r cc,fun _ _ => cost_lower sep⟩

theorem cubic_exact [Fintype ι] [Fintype J] (a b : J → ι)
    (ne : ∀ i, a i ≠ b i)
    (distinct : ∀ i j, (a i = a j ∨ a i = b j) → (b i = a j ∨ b i = b j) → i=j) :
    Optimal (core (pairs a b)) (Fintype.card ι + 2 * Fintype.card J) := by
  obtain ⟨_,r,c⟩ := pairs_bank a b
  have e := layer_exact (pair_separate a b ne distinct) r c
  rwa [Fintype.card_sum,show Fintype.card J + (Fintype.card ι + Fintype.card J)
       = Fintype.card ι + 2 * Fintype.card J by omega] at e

/-- Complete graph, with an edge for every pair i < j. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem complete_cubic (n : ℕ) :
    Optimal (core (pairs (fun e : Edge n => e.val.1) (fun e => e.val.2)))
      (n + 2 * Fintype.card (Edge n)) := by
  suffices h : Optimal (core (pairs (fun e : Edge n => e.val.1) (fun e => e.val.2))) (Fintype.card (Fin n) + 2 * Fintype.card (Edge n)) by simpa using h
  apply cubic_exact
  · intro e; exact ne_of_lt e.property
  · intro i j h g
    have a := i.property
    have b := j.property
    apply Subtype.ext
    apply Prod.ext <;> rcases h with h|h <;> rcases g with g|g <;> omega

#print axioms auxiliary_lower
#print axioms cost_lower
#print axioms layer_exact
#print axioms cubic_exact
#print axioms complete_cubic
end C07Poly
