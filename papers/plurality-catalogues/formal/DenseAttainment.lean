import TripleConverse
import DenseMass
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace BinaryRecognition
open Finset
open scoped BigOperators
noncomputable section
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Hypergeometric numerator for a fixed list in the explicit balanced-cut experiment. -/
theorem occupancyCount (S : Finset L) (m h : ℕ) (hh : h ≤ m) :
    (((univ : Finset L).powersetCard m).filter (fun A => (A ∩ S).card = h)).card =
      S.card.choose h * (Fintype.card L - S.card).choose (m-h) := by
  classical
  let T := (univ : Finset L) \ S
  have sub (A B : Finset L) (hA : A ⊆ S) (hB : B ⊆ T) :
      (A ∪ B) ∩ S = A ∧ (A ∪ B) \ S = B ∧ Disjoint A B := by
    have outside (a : L) (hb : a ∈ B) : a ∉ S := (mem_sdiff.mp (hB hb)).2
    refine ⟨?_,?_,?_⟩
    · ext a
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨hab,hs⟩ => hab.elim id (fun hb => (outside _ hb hs).elim),
        fun ha => ⟨Or.inl ha,hA ha⟩⟩
    · ext a
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨hab,hs⟩ => hab.elim (fun ha => (hs (hA ha)).elim) id,
        fun hb => ⟨Or.inr hb,outside _ hb⟩⟩
    · exact disjoint_left.mpr (fun _ ha hb => outside _ hb (hA ha))
  calc
    _ = ((S.powersetCard h) ×ˢ (T.powersetCard (m-h))).card := by
      apply card_bij' (fun A _ => (A ∩ S,A \ S)) (fun p _ => p.1 ∪ p.2)
      · intro A ha
        simp only [mem_filter,mem_powersetCard,subset_univ,true_and] at ha
        apply mem_product.mpr
        refine ⟨mem_powersetCard.mpr ⟨inter_subset_right,ha.2⟩,mem_powersetCard.mpr ⟨?_,?_⟩⟩
        · intro x hx
          exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
        · change (A \ S).card = m-h
          have hsum := card_sdiff_add_card_inter A S
          rw [ha.1,ha.2] at hsum
          omega
      · rintro ⟨A,B⟩ hp
        obtain ⟨ha,hb⟩ := mem_product.mp hp
        obtain ⟨ha',ha''⟩ := mem_powersetCard.mp ha
        obtain ⟨hb',hb''⟩ := mem_powersetCard.mp hb
        obtain ⟨h1,_,h3⟩ := sub A B ha' hb'
        apply mem_filter.mpr
        refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by simpa only [h1] using ha''⟩
        rw [card_union_of_disjoint h3,ha'',hb'']; omega
      · intro A _
        simpa only [union_comm] using sdiff_union_inter A S
      · rintro ⟨A,B⟩ hp
        obtain ⟨ha,hb⟩ := mem_product.mp hp
        obtain ⟨h1,h2,_⟩ := sub A B (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1
        exact Prod.ext h1 h2
    _ = _ := by simp [card_product,card_powersetCard,T,card_sdiff (subset_univ S)]

def denseWeight (m : ℕ) (A : Finset L) : ℝ :=
  if A ∈ (univ : Finset L).powersetCard m then
    1 / ((Fintype.card L).choose m : ℝ) else 0

def denseQuestion (A : Finset L) (l : L) : Bool := decide (l ∈ A)
def occupancyEvent (S : Finset L) (h : ℕ) (A : Finset L) : ℝ :=
  if (A ∩ S).card = h then 1 else 0

lemma denseNonnegative (m : ℕ) (A : Finset L) : 0 ≤ denseWeight m A := by
  unfold denseWeight; split <;> positivity

lemma denseTotal (m : ℕ) (hm : m ≤ Fintype.card L) :
    (∑ A : Finset L, denseWeight m A) = 1 := by
  classical
  have hc : (0:ℝ) < (Fintype.card L).choose m := by exact_mod_cast Nat.choose_pos hm
  simp only [denseWeight, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,card_powersetCard,card_univ]
  field_simp

lemma denseOccupancy (m h : ℕ) (hh : h ≤ m) (S : Finset L) :
    mean (denseWeight m) (occupancyEvent S h) =
    (S.card.choose h:ℝ) * ((Fintype.card L-S.card).choose (m-h):ℝ) /
      ((Fintype.card L).choose m:ℝ) := by
  classical
  simp only [mean,denseWeight,ite_mul,zero_mul,Finset.sum_ite_mem,univ_inter]
  simp only [← Finset.mul_sum, occupancyEvent,sum_boole,occupancyCount S m h hh,
    Nat.cast_mul]
  ring

lemma denseAmplitude (S A : Finset L) :
    amplitude S (denseQuestion A) = magnitude S.card (A ∩ S).card := by
  unfold amplitude positives
  congr 2
  ext l
  simp [denseQuestion,and_comm]

lemma pairEvent (a b : L) (hab : a ≠ b) (A : Finset L) :
    unequal (denseQuestion A a) (denseQuestion A b) =
      occupancyEvent {a,b} 1 A := by
  classical
  have interEq : A ∩ {a,b} = ({a,b}:Finset L).filter (· ∈ A) := by
    ext l; simp [and_comm]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    simp [unequal,denseQuestion,occupancyEvent,interEq,filter_insert,filter_singleton,hb,ha,hab]

lemma fourEvent (S : Finset L) (hs : S.card = 4) (A : Finset L) :
    four (amplitude S (denseQuestion A)) = occupancyEvent S 0 A + occupancyEvent S 4 A := by
  have le := card_le_card (inter_subset_right (s₁:=A) (s₂:=S))
  rw [denseAmplitude]
  simp only [hs] at le ⊢
  rcases (show (A∩S).card = 0 ∨ (A∩S).card = 1 ∨ (A∩S).card = 2 ∨
      (A∩S).card = 3 ∨ (A∩S).card = 4 by omega) with h|h|h|h|h <;>
    norm_num [four,magnitude,occupancyEvent,h]

lemma sixEvent (S : Finset L) (hs : S.card = 6) (A : Finset L) :
    occupancyEvent S 3 A ≤ six (amplitude S (denseQuestion A)) := by
  rw [denseAmplitude,hs]
  by_cases h : (A∩S).card = 3
  · norm_num [six,magnitude,occupancyEvent,h]
  · simp [occupancyEvent,h,six]; split <;> norm_num

lemma emptyAmplitude (S : Finset L) :
    amplitude S (fun _ => false) = S.card := by
  simp [amplitude,positives,magnitude]
  intro h; simp [h]

/-- Combining the exact small-list numerical values with an explicit
finite balanced-cut measure. The final wrapper supplies the numerical values. -/
theorem balancedAt (m : ℕ) (hm : 2 ≤ m) (hn : Fintype.card L = 2*m)
    (pairMass : 2*scale m*((Nat.choose 2 1:ℝ) *
      ((2*m-2).choose (m-1):ℝ) / ((2*m).choose m:ℝ)) = 1)
    (fourMass : 9 ≤ m → (1:ℝ)/16 ≤
      (Nat.choose 4 0:ℝ)*((2*m-4).choose (m-0):ℝ)/((2*m).choose m:ℝ) +
      (Nat.choose 4 4:ℝ)*((2*m-4).choose (m-4):ℝ)/((2*m).choose m:ℝ))
    (sixMass : 9 ≤ m → (1:ℝ)/16 ≤
      (Nat.choose 6 3:ℝ)*((2*m-6).choose (m-3):ℝ)/((2*m).choose m:ℝ)) :
    ∀ S : Finset L, 2 ≤ S.card → 3*((S.card:ℝ)-1) ≤
      8*scale m*mean (denseWeight m) (fun A => (minority S (denseQuestion A):ℝ)) := by
  classical
  have m1 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < 2*m := by linarith
  have lo : 0 ≤ scale m := div_nonneg (by linarith) hp.le
  have hi : scale m ≤ 1 := (div_le_one hp).mpr (by linarith)
  have pair (a b : L) (hab : a ≠ b) :
      2*scale m*mean (denseWeight m) (fun A => unequal (denseQuestion A a) (denseQuestion A b)) = 1 := by
    simp_rw [pairEvent a b hab]
    rw [denseOccupancy m 1 (by omega)]
    simpa only [card_pair hab,hn] using pairMass
  apply (recognition_given_pairs _ lo hi _ (denseNonnegative m) (denseTotal _ (by omega)) denseQuestion pair).mpr
  intro S _
  have small (p : ℝ) (p0 : 0 ≤ p) (hs : m ≤ 8) : 1 ≤ 16*((1-scale m) + scale m*p) := by
    have hs' : (m:ℝ) ≤ 8 := by exact_mod_cast hs
    have hgap : (1:ℝ)/16 ≤ 1-scale m := by
      unfold scale
      have id : 1-(2*(m:ℝ)-1)/(2*m) = 1/(2*m) := by field_simp
      rw [id]
      exact (le_div_iff₀ hp).mpr (by linarith)
    linarith [mul_nonneg lo p0]
  have large (p : ℝ) (p1 : (1:ℝ)/16 ≤ p) : 1 ≤ 16*((1-scale m) + scale m*p) := by
    nlinarith [mul_nonneg lo (sub_nonneg.mpr p1)]
  constructor
  · intro hs
    rw [augMean]
    simp only [augQuestion,emptyAmplitude,hs,four,if_true,mul_one]
    change 1 ≤ 16*((1-scale m) + scale m*mean (denseWeight m) (fun A => four (amplitude S (denseQuestion A))))
    by_cases h : 9 ≤ m
    · apply large
      simp_rw [fourEvent S hs, plus, denseOccupancy m 0 (by omega),denseOccupancy m 4 (by omega),hn,hs]
      exact fourMass h
    · apply small _ _ (by omega)
      apply sum_nonneg; intro A _
      exact mul_nonneg (denseNonnegative _ _) (by dsimp only [four]; split <;> norm_num)
  · intro hs
    rw [augMean]
    simp only [augQuestion,emptyAmplitude,hs,six,or_true,if_true,mul_one]
    change 1 ≤ 16*((1-scale m) + scale m*mean (denseWeight m) (fun A => six (amplitude S (denseQuestion A))))
    by_cases h : 9 ≤ m
    · apply large
      apply le_trans _ (monotoneMean (denseNonnegative _) (sixEvent S hs))
      rw [denseOccupancy m 3 (by omega),hn,hs]
      exact sixMass h
    · apply small _ _ (by omega)
      apply sum_nonneg; intro A _
      exact mul_nonneg (denseNonnegative _ _) (by dsimp only [six]; split <;> norm_num)

theorem restrictedAt {K : Type*} (embed : K ↪ L) (C : ℝ) (w : Finset L → ℝ)
    (q : Finset L → L → Bool)
    (h : ∀ S : Finset L, 2 ≤ S.card →
      3*((S.card:ℝ)-1) ≤ C*mean w (fun A => (minority S (q A):ℝ))) :
    ∀ S : Finset K, 2 ≤ S.card →
      3*((S.card:ℝ)-1) ≤ C*mean w (fun A => (minority S (fun x => q A (embed x)):ℝ)) := by
  intro S hs
  have idm (A : Finset L) :
      minority (S.map embed) (q A) = minority S (fun x => q A (embed x)) := by
    simp [minority,positives,filter_map, Function.comp_def]
  have hh := h (S.map embed) (by simpa using hs)
  simpa only [idm,card_map] using hh

theorem denseEvenAttains (m : ℕ) (hm : 2 ≤ m) (hn : Fintype.card L = 2*m) :
    ∀ S : Finset L, 2 ≤ S.card → 3*((S.card:ℝ)-1) ≤
      8*scale m*mean (denseWeight m) (fun A => (minority S (denseQuestion A):ℝ)) := by
  apply balancedAt m hm hn
  · simpa only [scale,denseMass] using densePair m hm
  · exact fun h => by simpa only [denseMass] using denseFour m h
  · exact fun h => by simpa only [denseMass] using denseSix m h

#print axioms denseEvenAttains
#print axioms balancedAt
#print axioms restrictedAt

#print axioms denseOccupancy

#print axioms occupancyCount
end
end BinaryRecognition
