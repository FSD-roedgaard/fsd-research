import Cubic
import Bent

namespace C07Poly
open C07Elim
open scoped Classical

theorem graph_bent_optimum {ι J : Type} [Fintype ι] [Fintype J] (a b : J → ι)
    (ne : ∀ i, a i ≠ b i)
    (distinct : ∀ i j, (a i = a j ∨ a i = b j) → (b i = a j ∨ b i = b j) → i=j) :
    Bent (ip (core (pairs a b))) ∧
      Optimal (core (pairs a b)) (Fintype.card ι + 2 * Fintype.card J) :=
  ⟨bent_ip _, cubic_exact a b ne distinct⟩

def splitEdges (n : ℕ) : (Fin n × Fin n) ≃ Fin n ⊕ (Edge n ⊕ Edge n) where
  toFun p := if a : p.1 < p.2 then .inr (.inl ⟨p,a⟩)
             else if b : p.2 < p.1 then .inr (.inr ⟨(p.2,p.1),b⟩) else .inl p.1
  invFun
    | .inl i => (i,i)
    | .inr (.inl e) => e.val
    | .inr (.inr e) => (e.val.2,e.val.1)
  left_inv := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst j; simp
    · simp [h,not_lt.mpr (le_of_lt h)]
  right_inv := by
    rintro (i | e | e)
    · simp
    · simp [e.property]
    · simp [e.property,not_lt.mpr (le_of_lt e.property)]

theorem square (n : ℕ) : n + 2 * Fintype.card (Edge n) = n^2 := by
  have e := Fintype.card_congr (splitEdges n)
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at e
  rw [pow_two]; omega

theorem complete_optimum (n : ℕ) :
    let P := pairs (fun e : Edge n => e.val.1) (fun e => e.val.2)
    Bent (ip (core P)) ∧ Optimal (core P) (n^2) ∧
      2 * Fintype.card (Fin n ⊕ Edge n) = n * (n+1) := by
  refine ⟨bent_ip _,?_,?_⟩
  · rw [← square]; exact complete_cubic n
  · rw [Fintype.card_sum,Fintype.card_fin,Nat.mul_add n n,Nat.mul_one,←pow_two,←square]; omega

#print axioms graph_bent_optimum
#print axioms square
#print axioms complete_optimum
end C07Poly
