import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Ordered Hamming neighbor pairs among sets of bounded support. The pair
    map records an orientation, its base, and its insertion/deletion choices. -/
namespace C02Oriented
open Finset
variable {α : Type} [DecidableEq α]

def volume (n r : Nat) := ∑ i ∈ range (r+1), n.choose i
def small (u : Finset α) (r : Nat) := (range (r+1)).biUnion (fun i => u.powersetCard i)

theorem small_mem {u a : Finset α} {r} (sub : a⊆u) (le : a.card≤r) :
    a ∈ small u r :=
  mem_biUnion.mpr ⟨a.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨sub,rfl⟩⟩

theorem small_volume (u : Finset α) (r) : (small u r).card ≤ volume u.card r := by
  apply card_biUnion_le.trans
  simp [volume]
theorem volume_mono {n m} (h : n≤m) (r) : volume n r ≤ volume m r :=
  sum_le_sum fun i _ => Nat.choose_le_choose i h
theorem small_pow (u : Finset α) (r) : (small u r).card ≤ 2^u.card := by
  rw [←card_powerset]
  apply card_le_card
  intro a ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  exact mem_powerset.mpr (mem_powersetCard.mp hi).1

def row (u a : Finset α) (k : Nat) : Finset (Finset α × Finset α) :=
  ((small u k) ×ˢ (small a (2*k))).image (fun p => (a,(a \ p.2) ∪ p.1))

theorem row_size (u a : Finset α) (k) : (row u a k).card ≤ (small u k).card*(small a (2*k)).card := by
  exact card_image_le.trans (card_product _ _).le

theorem insert_repair {u a b : Finset α} {k} (hb : b⊆u)
    (add : (b\a).card ≤ k) (del : (a\b).card ≤ 2*k) : (a,b) ∈ row u a k := by
  apply mem_image.mpr
  refine ⟨(b\a,a\b), mem_product.mpr
    ⟨small_mem (sdiff_subset.trans hb) add,small_mem sdiff_subset del⟩,?_⟩
  congr 1
  ext x
  simp only [mem_union,mem_sdiff]
  tauto

def neighborhood (f : Finset (Finset α)) (k : Nat) : Finset (Finset α × Finset α) :=
  (f ×ˢ f).filter (fun p => (p.1 \ p.2).card + (p.2 \ p.1).card ≤ 2*k)

theorem count_rows {u : Finset α} {f : Finset (Finset α)} {k N : Nat}
    (sub : ∀ a∈f, a ⊆ u) (bound : ∀ a∈f, (small a (2*k)).card ≤ N) :
    (neighborhood f k).card ≤ 2*f.card*volume u.card k*N := by
  let rows := f.biUnion (fun a => row u a k)
  have rows_bound : rows.card ≤ f.card * (volume u.card k * N) := by
    apply card_biUnion_le.trans
    calc ∑ a∈f, (row u a k).card ≤ ∑ _a∈f, volume u.card k * N :=
      sum_le_sum (fun a ha => (row_size u a k).trans (Nat.mul_le_mul (small_volume ..) (bound a ha)))
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have incl : neighborhood f k ⊆ rows ∪ rows.image Prod.swap := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hab,hk⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    change (a\b).card + (b\a).card ≤ 2*k at hk
    by_cases test : (b\a).card ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha,insert_repair (sub b hb) test (by omega)⟩)
    · have r : (b,a) ∈ rows := mem_biUnion.mpr ⟨b,hb,insert_repair (sub a ha) (by omega) (by omega)⟩
      exact mem_union_right _ (mem_image.mpr ⟨(b,a),r,rfl⟩)
  calc (neighborhood f k).card ≤ (rows ∪ rows.image Prod.swap).card := card_le_card incl
    _ ≤ rows.card + (rows.image Prod.swap).card := card_union_le _ _
    _ ≤ rows.card + rows.card := Nat.add_le_add_left card_image_le _
    _ ≤ f.card * (volume u.card k * N) + f.card * (volume u.card k * N) :=
      Nat.add_le_add rows_bound rows_bound
    _ = _ := by ring

theorem bounded_weight_pairs {u : Finset α} {f : Finset (Finset α)} {k T : Nat}
    (sub : ∀ a∈f, a ⊆ u) (weight : ∀ a∈f, a.card ≤ T) :
    (neighborhood f k).card ≤ 2*f.card*volume u.card k*2^T :=
  count_rows sub (fun a ha => (small_pow a (2*k)).trans (Nat.pow_le_pow_right (by decide) (weight a ha)))

theorem deletion_ball_bound {u : Finset α} {f : Finset (Finset α)} {k T : Nat}
    (sub : ∀ a∈f, a ⊆ u) (weight : ∀ a∈f, a.card ≤ T) :
    (neighborhood f k).card ≤ 2*f.card*volume u.card k*volume T (2*k) :=
  count_rows sub (fun a ha => (small_volume a (2*k)).trans (volume_mono (weight a ha) (2*k)))

#print axioms bounded_weight_pairs
#print axioms deletion_ball_bound
end C02Oriented
