import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Greedy doubling of covered sets and a Vandermonde length lift. -/
namespace C03Cover
open Finset BigOperators

section Greedy
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def survive (s : Finset G) (v : G) := s.filter (fun x => x+v ∈ s)

theorem survival_total (s : Finset G) :
    ∑ v, (survive s v).card = s.card^2 := by
  classical
  simp only [survive, Finset.card_filter]
  rw [Finset.sum_comm]
  have line (x : G) : (∑ v : G, if x+v ∈ s then 1 else 0 : ℕ) = s.card := by
    let e : G ≃ G := Equiv.addLeft x
    have h := e.sum_comp (fun y => if y ∈ s then (1 : ℕ) else 0)
    change (∑ v : G, if e v ∈ s then 1 else 0 : ℕ) = _
    rw [h]
    simp [Finset.sum_boole]
  simp_rw [line]
  simp [pow_two]

theorem best_translation (s : Finset G) :
    ∃v : G, Fintype.card G * (survive s v).card ≤ s.card^2 := by
  obtain ⟨v,_,hv⟩ := exists_min_image (univ : Finset G) (fun y => (survive s y).card) univ_nonempty
  refine ⟨v,?_⟩
  rw [← survival_total]
  calc
    _ = ∑ _y : G, (survive s v).card := by simp
    _ ≤ _ := sum_le_sum (fun y hy => hv y hy)

/-- Starting from the uncovered points, this recursion intersects all
    binary subset translates of the original uncovered set. -/
def holes (s : Finset G) : List G → Finset G
  | [] => s
  | v :: tail => survive (holes s tail) v

theorem greedy (s : Finset G) (b : Nat) :
    ∃ vs : List G, vs.length = b ∧
      (holes s vs).card * Fintype.card G^(2^b) ≤ Fintype.card G * s.card^(2^b) := by
  induction b with
  | zero => exact ⟨[],rfl,by simp [holes,Nat.mul_comm]⟩
  | succ b ih =>
    obtain ⟨vs,hvs,ih⟩ := ih
    obtain ⟨v,hv⟩ := best_translation (holes s vs)
    refine ⟨v::vs,by simp [hvs],?_⟩
    let N := Fintype.card G
    let H := (holes s vs).card
    let Y := (survive (holes s vs) v).card
    let p := 2^b
    change N * Y ≤ H^2 at hv
    change H * N^p ≤ N * s.card^p at ih
    change Y * N^(2^(b+1)) ≤ N * s.card^(2^(b+1))
    rw [pow_succ]
    change Y * N^(p*2) ≤ N * s.card^(p*2)
    apply Nat.le_of_mul_le_mul_left (c:=N) _ (by exact Fintype.card_pos (α:=G))
    calc
      N * (Y * N^(p*2)) = (N*Y) * (N^p)^2 := by rw [pow_mul]; ring
      _ ≤ H^2 * (N^p)^2 := Nat.mul_le_mul_right _ hv
      _ = (H * N^p)^2 := (mul_pow ..).symm
      _ ≤ (N * s.card^p)^2 := Nat.pow_le_pow_left ih _
      _ = N * (N * s.card^(p*2)) := by rw [pow_mul]; ring
end Greedy

end C03Cover
