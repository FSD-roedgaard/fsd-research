/-
Finite reverse branching bound. A state can include the entire history.
Each entry of next x represents one move, so repeated states contribute
with multiplicity. Hits count source states of moves, including the root
and excluding the terminal state. The application to order extensions
needs separate arguments for the branching caps and the path bijection.
-/
import Std

namespace G04.Backward

variable {α : Type}

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | y :: ys => f y + total f ys

theorem total_cap (f : α → Nat) (ys : List α) (cap : Nat)
    (h : ∀ y, f y ≤ cap) : total f ys ≤ ys.length * cap := by
  induction ys with
  | nil => simp [total]
  | cons y ys ih =>
    rw [total, List.length_cons, Nat.succ_mul, Nat.add_comm (ys.length * cap)]
    exact Nat.add_le_add (h y) ih

/-- Number of paths of n moves from x with at least k hits. -/
def paths (next : α → List α) (hit : α → Bool) : Nat → α → Nat → Nat
  | 0, _, k => if k = 0 then 1 else 0
  | n+1, x, k =>
    total (fun y => paths next hit n y (if hit x then k-1 else k)) (next x)

theorem impossible (next : α → List α) (hit : α → Bool) (n : Nat) (x : α)
    (k : Nat) (hk : n < k) : paths next hit n x k = 0 := by
  induction n generalizing x k with
  | zero => simp [paths, Nat.ne_of_gt hk]
  | succ n ih =>
    rw [paths]
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_trans (total_cap _ _ 0 ?_) (by simp)
    intro y
    exact Nat.le_of_eq (ih y _ (by split <;> omega))

/-- Uniform branching cap B and hit-state cap A. No mask factor is needed. -/
theorem reverse_bound (next : α → List α) (hit : α → Bool) (A B : Nat)
    (degree : ∀ x, (next x).length ≤ B)
    (saving : ∀ x, hit x = true → (next x).length ≤ A)
    (n : Nat) (x : α) (k : Nat) :
    paths next hit n x k ≤ A ^ k * B ^ (n-k) := by
  induction n generalizing x k with
  | zero =>
    cases k with
    | zero => simp [paths]
    | succ k => simp [paths]
  | succ n ih =>
    by_cases hk : k ≤ n+1
    · rw [paths]
      by_cases hs : hit x = true ∧ k ≠ 0
      · obtain ⟨hx, hk0⟩ := hs
        cases k with
        | zero => contradiction
        | succ j =>
          simp only [hx, if_true, Nat.succ_sub_one, Nat.succ_sub_succ_eq_sub]
          apply Nat.le_trans (total_cap _ _ _ (fun y => ih y j))
          apply Nat.le_trans (Nat.mul_le_mul_right _ (saving x hx))
          rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm A (A ^ j)]
          exact Nat.le_refl _
      · have he : (if hit x then k-1 else k) = k := by
          split
          · have : k = 0 := by
              by_cases hz : k = 0
              · exact hz
              · exact False.elim (hs ⟨by assumption, hz⟩)
            simp [this]
          · rfl
        simp only [he]
        by_cases hkn : k ≤ n
        · apply Nat.le_trans (total_cap _ _ _ (fun y => ih y k))
          apply Nat.le_trans (Nat.mul_le_mul_right _ (degree x))
          rw [Nat.mul_comm B, Nat.mul_assoc, Nat.succ_sub hkn, Nat.pow_succ]
          exact Nat.le_refl _
        · apply Nat.le_trans (total_cap _ _ 0 ?_) (by simp)
          intro y
          exact Nat.le_of_eq (impossible next hit n y k (by omega))
    · rw [impossible next hit (n+1) x k (by omega)]
      exact Nat.zero_le _

#print axioms total_cap
#print axioms impossible
#print axioms reverse_bound

end G04.Backward
