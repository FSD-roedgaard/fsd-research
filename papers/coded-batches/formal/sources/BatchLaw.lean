import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

/-! C04. Weighted finite batches. The Bellman bound applies to every history state
    with stay-or-rise rank transitions and the specified conditional holding bounds. -/
namespace C04Batch
open Finset

def mix (p a b : ℚ) := p*a + (1-p)*b

theorem mix_between {p a b : ℚ} (h : 0 ≤ p ∧ p ≤ 1) (ab : a ≤ b) :
    a ≤ mix p a b ∧ mix p a b ≤ b := by
  unfold mix
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr ab)]
  · nlinarith [mul_nonneg h.1 (sub_nonneg.mpr ab)]

theorem mix_antitone {p h a b : ℚ} (ph : p ≤ h) (ab : a ≤ b) : mix h a b ≤ mix p a b := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr ph) (sub_nonneg.mpr ab)]

def envelope (v : ℕ → ℚ) : List (ℕ → ℚ) → ℕ → ℚ
  | [], j => v j
  | h :: rest, j => mix (h j) (envelope v rest j) (envelope v rest (j+1))

theorem envelope_step {v : ℕ → ℚ} (hv : ∀ j, v j ≤ v (j+1))
    (hs : List (ℕ → ℚ)) (prob : ∀ h ∈ hs, ∀ j, 0 ≤ h j ∧ h j ≤ 1) :
    ∀ j, envelope v hs j ≤ envelope v hs (j+1) := by
  induction hs with
  | nil => exact hv
  | cons h hs ih =>
    intro j
    have rest := ih (fun a ha => prob a (List.mem_cons_of_mem h ha))
    have now := prob h List.mem_cons_self
    exact (mix_between (now j) (rest j)).2.trans (mix_between (now (j+1)) (rest (j+1))).1

def weighted {S I : Type*} [Fintype I] (weights : S → I → ℚ) (next : S → I → S)
    (value : S → ℚ) (s : S) : ℚ := ∑ i, weights s i * value (next s i)

def stay {S I : Type*} [Fintype I] (weights : S → I → ℚ) (next : S → I → S)
    (rank : S → ℕ) (s : S) : ℚ := ∑ i, if rank (next s i) = rank s then weights s i else 0

theorem one_step {S I : Type*} [Fintype I] (weights : S → I → ℚ) (next : S → I → S)
    (rank : S → ℕ) (f : ℕ → ℚ) (s : S) (one : ∑ i, weights s i = 1)
    (step : ∀ i, rank (next s i) = rank s ∨ rank (next s i) = rank s + 1) :
    weighted weights next (fun t => f (rank t)) s =
      mix (stay weights next rank s) (f (rank s)) (f (rank s+1)) := by
  classical
  have eq : ∀ i, weights s i * f (rank (next s i)) =
    weights s i * f (rank s+1) +
     (if rank (next s i) = rank s then weights s i else 0) * (f (rank s)-f (rank s+1)) := by
    intro i
    rcases step i with e|e
    · rw [e,if_pos rfl]; ring
    · rw [e,if_neg (by omega)]; ring
  unfold weighted stay mix
  simp_rw [eq]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,one]
  ring

structure Stage (S I : Type*) where
  weights : S → I → ℚ
  next : S → I → S
  holding : ℕ → ℚ

def valid {S I : Type*} [Fintype I] (r : S → ℕ) (a : Stage S I) : Prop :=
  (∀ s i, 0 ≤ a.weights s i) ∧ (∀ s, ∑ i, a.weights s i = 1) ∧
  (∀ s i, r (a.next s i) = r s ∨ r (a.next s i) = r s + 1) ∧
  (∀ s, stay a.weights a.next r s ≤ a.holding (r s)) ∧
  (∀ j, 0 ≤ a.holding j ∧ a.holding j ≤ 1)

def actual {S I : Type*} [Fintype I] (f : S → ℚ) : List (Stage S I) → S → ℚ
  | [], s => f s
  | a :: rest, s => weighted a.weights a.next (actual f rest) s

theorem stochastic_bound {S I : Type*} [Fintype I] (r : S → ℕ) (v : ℕ → ℚ)
    (hv : ∀ j, v j ≤ v (j+1)) (l : List (Stage S I)) (ok : ∀ a ∈ l, valid r a) (s : S) :
    envelope v (l.map Stage.holding) (r s) ≤ actual (fun t => v (r t)) l s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a l ih =>
    have good := ok a List.mem_cons_self
    obtain ⟨positive,one,step,upper,values⟩ := good
    have tail : ∀ b ∈ l, valid r b := fun b hb => ok b (List.mem_cons_of_mem a hb)
    have ev := envelope_step hv (l.map Stage.holding) (by
      intro h hh
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
      exact (tail b hb).2.2.2.2)
    let E := envelope v (l.map Stage.holding)
    change mix (a.holding (r s)) (E (r s)) (E (r s+1)) ≤ _
    calc
      _ ≤ mix (stay a.weights a.next r s) (E (r s)) (E (r s+1)) :=
        mix_antitone (upper s) (ev (r s))
      _ = weighted a.weights a.next (fun t => E (r t)) s :=
        (one_step _ _ _ _ _ (one s) (step s)).symm
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih tail (a.next s i)) (positive s i))

theorem stochastic_attainment {S I : Type*} [Fintype I] (r : S → ℕ) (v : ℕ → ℚ)
    (l : List (Stage S I)) (ok : ∀ a ∈ l, valid r a)
    (sharp : ∀ a ∈ l, ∀ s, stay a.weights a.next r s = a.holding (r s)) (s : S) :
    actual (fun t => v (r t)) l s = envelope v (l.map Stage.holding) (r s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have good := ok a List.mem_cons_self
    have tail := fun b (hb : b ∈ l) => ok b (List.mem_cons_of_mem a hb)
    have eq := fun b (hb : b ∈ l) => sharp b (List.mem_cons_of_mem a hb)
    have hass := sharp a List.mem_cons_self s
    change weighted _ _ (actual _ l) s = _
    rw [show actual (fun t => v (r t)) l = (fun t => envelope v (l.map Stage.holding) (r t)) from
      funext (ih tail eq)]
    rw [one_step _ _ _ _ _ (good.2.1 s) (good.2.2.1 s),hass]
    rfl

/-- Fourier expansion for the probability of simultaneously passing all binary parity tests. -/
def sgn (b : Bool) : ℚ := if b then -1 else 1

def passes {I X : Type*} [Fintype I] (test : I → X → Bool) (x : X) : Bool :=
  decide (∀ i, test i x = false)

theorem pointwise {I X : Type*} [Fintype I] (test : I → X → Bool) (x : X) :
    (∏ i, (1 + sgn (test i x))) =
      if passes test x then (2:ℚ)^Fintype.card I else 0 := by
  classical
  by_cases h : ∀ i, test i x = false
  · have hp : passes test x = true := by simp [passes, h]
    simp [hp, h, sgn]
    norm_num
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hi' : test i x = true := by cases e : test i x <;> simp_all
    have hp : passes test x = false := by
      have contra : ¬ (∀ j, test j x = false) := fun all => hi (all i)
      simp [passes,contra]
    simp only [hp, Bool.false_eq_true, if_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sgn,hi'])

def mass {I X : Type*} [Fintype I] [Fintype X] (test : I → X → Bool) (w : X → ℚ) : ℚ :=
  ∑ x, if passes test x then w x else 0

def coeff {I X : Type*} [Fintype X] (test : I → X → Bool) (w : X → ℚ)
    (t : Finset I) : ℚ :=
  ∑ x, w x * ∏ i ∈ t, sgn (test i x)

theorem fourier_mass {I X : Type*} [Fintype I] [Fintype X] (test : I → X → Bool) (w : X → ℚ) :
    mass test w * 2^Fintype.card I = ∑ t ∈ (univ : Finset I).powerset, coeff test w t := by
  classical
  unfold mass coeff
  rw [Finset.sum_mul, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum,← Finset.prod_one_add,pointwise]
  cases e : passes test x <;> simp

theorem envelope_mass {I X : Type*} [Fintype I] [Fintype X] (test : I → X → Bool)
    (w : X → ℚ) (one : ∑ x, w x = 1) (L : ℚ)
    (bound : ∀ t : Finset I, t ≠ ∅ → coeff test w t ≤ L) :
    mass test w * 2^Fintype.card I ≤ 1 + ((2:ℚ)^Fintype.card I-1)*L := by
  classical
  let pts := (univ : Finset I).powerset
  have he : ∅ ∈ pts := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hzero : coeff test w ∅ = 1 := by simpa [coeff] using one
  have hsize : ((pts.erase ∅).card : ℚ) = 2^Fintype.card I-1 := by
    have hcard := Finset.card_erase_add_one he
    have e : pts.card = 2^Fintype.card I := by simp [pts]
    have hn : ((pts.erase ∅).card : ℚ)+1 = (2:ℚ)^Fintype.card I := by
      exact_mod_cast hcard.trans e
    linarith
  rw [fourier_mass,← Finset.sum_erase_add _ _ he,hzero]
  have part : (∑ t ∈ pts.erase ∅, coeff test w t) ≤ ∑ _t ∈ pts.erase ∅, L :=
    Finset.sum_le_sum (fun t ht => bound t (Finset.ne_of_mem_erase ht))
  simp only [Finset.sum_const,nsmul_eq_mul,hsize] at part
  linarith

/-- Expected terminal rank for the verified moderate-weight transition counts. -/
def codedMean : ℕ → ℕ → ℚ
  | 0, j => min j 3
  | n+1, j =>
    match j with
    | 0 => mix (1/5) (codedMean n 0) (codedMean n 1)
    | 1 => mix (11/35) (codedMean n 1) (codedMean n 2)
    | 2 => mix (19/35) (codedMean n 2) (codedMean n 3)
    | _+3 => 3

theorem mean_formulas (n : ℕ) :
    codedMean n 0 = 3-7*(19/35:ℚ)^n+7*(11/35:ℚ)^n-3*(1/5:ℚ)^n ∧
    codedMean n 1 = 3-3*(19/35:ℚ)^n+(11/35:ℚ)^n ∧
    codedMean n 2 = 3-(19/35:ℚ)^n ∧ codedMean n 3 = 3 := by
  induction n with
  | zero => norm_num [codedMean]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [codedMean,pow_succ,a,b,c,d,mix]
    constructor
    · ring
    constructor
    · ring
    constructor
    · ring
    · trivial

/-- Complete seven-bit character averages in signed integer form. -/
def weight7 (m : ℕ) : ℕ := ((List.range 7).filter (fun i => m.testBit i)).length
def moderate (m : ℕ) : Bool := weight7 m == 3 || weight7 m == 4
def signedCount (m : ℕ) : ℤ :=
  ((List.range 128).filter moderate).foldl (fun z row =>
    z + if weight7 (m &&& row) % 2 == 0 then 1 else -1) 0
def expectedWalsh (k : ℕ) : ℤ :=
  if k == 0 then 70 else if k == 2 || k == 6 then -10 else if k == 4 then 6 else 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem walsh_table : (List.range 128).all (fun q =>
    signedCount q == expectedWalsh (weight7 q)) = true := by decide

theorem walsh_at (mask : ℕ) (h : mask < 128) :
    signedCount mask = expectedWalsh (weight7 mask) := by
  have hr := List.all_eq_true.mp walsh_table mask (List.mem_range.mpr h)
  simpa using hr

#print axioms mean_formulas
#print axioms walsh_table
#print axioms walsh_at
#print axioms fourier_mass
#print axioms envelope_mass
#print axioms one_step
#print axioms stochastic_bound
#print axioms stochastic_attainment
end C04Batch
