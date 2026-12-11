import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Plurality.PairColumns
variable {α : Type*} [DecidableEq α]
def answer (P : Finset α) (x : α) : Option α := if x ∈ P then none else some x

theorem arity {q : ℕ} (P : Finset (Fin (q+1))) (hP : P.card=2) :
    (Finset.univ.image (answer P)).card ≤ q := by
  let U : Finset (Fin (q+1)) := Finset.univ
  have I : Finset.univ.image (answer P) ⊆ insert none ((U \ P).image some) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    by_cases hx : x ∈ P
    · simp [answer,hx]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨x,by simp [U,hx],by simp [answer,hx]⟩
  have hc : (U \ P).card = q+1-2 := by
    rw [Finset.card_sdiff (Finset.subset_univ _), hP]; simp [U]
  have := Finset.card_le_card I
  have := Finset.card_insert_le none ((U \ P).image some)
  have hi : ((U \ P).image some).card ≤ (U \ P).card := Finset.card_image_le
  have qt : 2 ≤ q+1 := by simpa [hP] using Finset.card_le_card (Finset.subset_univ P)
  omega

theorem plurality (S P : Finset α) (hS : S.Nonempty) (hP : P.card=2) :
    let m := if P⊆S then 2 else 1
    (∃ y, (S.filter fun x => answer P x = y).card=m) ∧
      ∀ y,(S.filter fun x => answer P x = y).card≤m := by
  change (∃ y, _=(if P⊆S then 2 else 1)) ∧ _
  have hnone : (S.filter fun x => answer P x = none)= S ∩ P := by
    ext x
    by_cases h : x ∈ P <;> simp [answer,h]
  have hsingle (a : α) : (S.filter fun x => answer P x=some a) ⊆ {a} := by
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    by_cases h : x∈P <;> simp_all [answer]
  have hle (a : α) : (S.filter fun x => answer P x=some a).card≤1 :=
    (Finset.card_le_card (hsingle a)).trans (by simp)
  by_cases h : P⊆S
  · simp only [if_pos h]
    have E : (S.filter fun x => answer P x=none).card=2 := by
      rw [hnone,Finset.inter_eq_right.mpr h,hP]
    refine ⟨⟨none,E⟩,?_⟩
    intro y
    cases y with
    | none => exact E.le
    | some a => exact (hle a).trans (by decide)
  · simp only [if_neg h]
    have ub (y : Option α) : (S.filter fun x => answer P x=y).card≤1 := by
      cases y with
      | some a => exact hle a
      | none =>
        rw [hnone]
        have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨@Finset.inter_subset_right _ _ S P,fun he => h (Finset.inter_eq_right.mp he)⟩)
        omega
    obtain ⟨s,hs⟩ := hS
    refine ⟨⟨answer P s, le_antisymm (ub _) ?_⟩,ub⟩
    exact Finset.one_le_card.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,rfl⟩⟩

theorem countedPairs [Fintype α] (S : Finset α) :
    (((Finset.univ : Finset α).powersetCard 2).filter fun P => P⊆S).card=S.card.choose 2 := by
  have E : ((Finset.univ : Finset α).powersetCard 2).filter (fun P => P⊆S) = S.powersetCard 2 := by
    ext P; simp [Finset.mem_powersetCard,and_comm]
  rw [E,Finset.card_powersetCard]

theorem unavoidable {q : ℕ} (f : Fin (q+1) → Fin q) :
    ∃ y,(Finset.univ.filter fun x => f x=y).card≥2 := by
  obtain ⟨x,z,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨f z,?_⟩
  have H : {x,z} ⊆ Finset.univ.filter (fun t => f t = f z) := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> simp [hf]
  simpa [hne] using Finset.card_le_card H

#print axioms arity
#print axioms plurality
#print axioms countedPairs
#print axioms unavoidable
end Plurality.PairColumns

namespace Plurality.DuplicatedPair

theorem shortPass (q j : ℝ) (hq : 2 ≤ q) (hj : j ≤ q) :
    1 - 1/q ≤ (1 - 1/q^2)*(1-j/(q*(q+1))) := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q+1 := by linarith
  have hw : 0 ≤ 1 - 1/q^2 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (sq_pos_of_pos h0)).mpr
    nlinarith
  calc
    1 - 1/q = (1 - 1/q^2)*(1-q/(q*(q+1))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hj (mul_pos h0 h1).le) _) hw

theorem fullFails (q : ℝ) (hq : 2 ≤ q) :
    (1 - 1/q^2)*(1-1/q) < 1-1/q := by
  have h0 : 0 < q := by linarith
  have hw : 1-1/q^2 < 1 := by have := one_div_pos.mpr (sq_pos_of_pos h0); linarith
  have ht : 0 < 1-1/q := sub_pos.mpr ((div_lt_one h0).mpr (by linarith))
  simpa using mul_lt_mul_of_pos_right hw ht

theorem normalizedPairLoss (q a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) :
    (((a+1).choose 2 : ℕ) : ℝ) / (((q+1).choose 2 : ℕ) : ℝ) / a =
      (a+1) / ((q:ℝ)*(q+1)) := by
  have A : (a+1) * a = (a+1).choose 2 * 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.succ_mul_choose_eq a 1
  have Q : (q+1) * q = (q+1).choose 2 * 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.succ_mul_choose_eq q 1
  have AR : ((a:ℝ)+1)*a = ((a+1).choose 2 : ℕ)* (2:ℝ) := by exact_mod_cast A
  have QR : ((q:ℝ)+1)*q = ((q+1).choose 2 : ℕ)* (2:ℝ) := by exact_mod_cast Q
  have pa : (0:ℝ)<a := by exact_mod_cast (show (0:ℕ)<a by omega)
  have pq : (0:ℝ)<q := by exact_mod_cast (show (0:ℕ)<q by omega)
  have pc : (0:ℝ)<((q+1).choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos (show 2≤q+1 by omega)
  have ps : (0:ℝ)<(q:ℝ)+1 := by linarith
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * ((q+1).choose 2 : ℕ)) AR,
    congrArg (fun x : ℝ => x * ((a+1).choose 2 : ℕ)) QR]

noncomputable def dilutedScore (q : ℕ) (S : Finset (Fin (q+1))) : ℝ :=
  (1-1/(q:ℝ)^2) * (1-((((Finset.univ : Finset (Fin (q+1))).powersetCard 2).filter
    (fun P => P⊆S)).card : ℝ) /
    (((Finset.univ : Finset (Fin (q+1))).powersetCard 2).card : ℝ) / ((S.card:ℝ)-1))

theorem scoreForm {q : ℕ} (hq : 2≤q) (S : Finset (Fin (q+1))) (hs : 2≤S.card) :
    dilutedScore q S=(1-1/(q:ℝ)^2)*(1-(S.card:ℝ)/((q:ℝ)*(q+1))) := by
  simp only [dilutedScore,PairColumns.countedPairs,Finset.card_powersetCard,Finset.card_fin]
  let a:=S.card-1
  have H : S.card=a+1 := by dsimp [a]; omega
  rw [H]
  push_cast
  simp only [add_sub_cancel_right]
  rw [normalizedPairLoss q a (by omega) (by dsimp [a];omega)]

theorem allSizes {q : ℕ} (hq : 2≤q) :
    (∀ S : Finset (Fin (q+1)), 2≤S.card → S.card≤q → 1-1/(q:ℝ)≤dilutedScore q S) ∧
      dilutedScore q Finset.univ<1-1/(q:ℝ) := by
  have qr : (2:ℝ)≤q := by exact_mod_cast hq
  constructor
  · intro S hs hmax
    rw [scoreForm hq S hs]
    exact shortPass q S.card qr (by exact_mod_cast hmax)
  · rw [scoreForm hq Finset.univ (by rw [Finset.card_fin];omega), Finset.card_fin]
    push_cast
    have qp : (q:ℝ)+1≠0 := by linarith
    have hh : ((q:ℝ)+1)/(q*((q:ℝ)+1))=1/q := by field_simp;ring
    rw [hh]
    exact fullFails q qr

#print axioms allSizes
#print axioms normalizedPairLoss
#print axioms shortPass
#print axioms fullFails
end Plurality.DuplicatedPair
