import Generators

noncomputable section
open Matrix FiniteRecords
open scoped ComplexOrder
namespace WordDecisions
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

abbrev Word (r : ℕ) := Fin r → Bool
def digit (b : Bool) : ℝ := if b then -1 else 1
def parity {r : ℕ} (q : Finset (Fin r)) (x : Word r) : ℝ := ∏ i ∈ q,digit (x i)
def flip {r : ℕ} (j : Fin r) (x : Word r) : Word r := Function.update x j (!(x j))

theorem flip_flip {r : ℕ} (j : Fin r) : Function.Involutive (flip j) := by
  intro x
  funext i
  by_cases h : i=j
  · subst i; simp [flip]
  · simp [flip,Function.update_of_ne h]

theorem parityFlip {r : ℕ} (q : Finset (Fin r)) (j : Fin r) (x : Word r) :
    parity q (flip j x) = (if j∈q then -1 else 1)*parity q x := by
  classical
  have e (i : Fin r) : digit (flip j x i)=(if j=i then -1 else 1)*digit (x i) := by
    by_cases h : i=j
    · subst i; cases h : x j <;> simp [flip,digit,h]
    · simp [flip,Function.update_of_ne h, Ne.symm h]
  simp only [parity,e,Finset.prod_mul_distrib]
  congr 1
  by_cases h : j∈q <;> simp [Finset.prod_ite_eq,h]

theorem paritySq {r : ℕ} (q : Finset (Fin r)) (x : Word r) : (parity q x)^2=1 := by
  have hd (i : Fin r) : (digit (x i))^2=1 := by cases x i <;> norm_num [digit]
  simp [parity,←Finset.prod_pow,hd]

theorem parityBalanced {r : ℕ} (q : Finset (Fin r)) (h : q.Nonempty) :
    ∑ x : Word r,parity q x=0 := by
  obtain ⟨i,hi⟩ := h
  have e := (flip_flip i).bijective.sum_comp (parity q)
  simp only [parityFlip,if_pos hi,neg_one_mul,Finset.sum_neg_distrib] at e
  linarith

theorem parityOrthogonal {r : ℕ} (u v : Finset (Fin r)) :
    (∑ x : Word r,parity u x * parity v x) =
    if u=v then (Fintype.card (Word r) : ℝ) else 0 := by
  classical
  by_cases h : u=v
  · subst v
    simp [← pow_two,paritySq]
  · obtain ⟨i,hi⟩ : ∃ i,¬(i∈u ↔ i∈v) := by
      by_contra! ho
      exact h (Finset.ext ho)
    have he := (flip_flip i).bijective.sum_comp (fun x => parity u x *parity v x)
    rw [if_neg h]
    by_cases hu : i∈u
    · have hv : i∉v := fun hv => hi ⟨fun _ => hv,fun _ => hu⟩
      simp only [parityFlip,if_pos hu,if_neg hv,one_mul,neg_one_mul,neg_mul,Finset.sum_neg_distrib] at he
      linarith
    · have hv : i∈v := by
        by_cases hv0 : i∈v
        · exact hv0
        · exact False.elim (hi ⟨fun h => (hu h).elim, fun h => (hv0 h).elim⟩)
      simp only [parityFlip,if_pos hv,if_neg hu,one_mul,neg_one_mul,mul_neg,Finset.sum_neg_distrib] at he
      linarith

def augPar {r : ℕ} (m : Finset (Fin r)) : Fin (r+1) → Finset (Fin r) :=
  Fin.cases m (fun i => {i})

theorem augInjective {r : ℕ} (m : Finset (Fin r)) (hm : ∀ i, m≠{i}) : Function.Injective (augPar m) := by
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (hm j h)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (hm i h.symm)
    | succ j => exact congrArg Fin.succ (Finset.singleton_injective h)

theorem orthAug {r : ℕ} (m : Finset (Fin r)) (hm : ∀ i, m≠{i}) (i j : Fin (r+1)) :
    (∑ x, parity (augPar m i) x * parity (augPar m j) x)=
    if i=j then (Fintype.card (Word r) : ℝ) else 0 := by
  rw [parityOrthogonal]
  simp only [(augInjective m hm).eq_iff]

 
theorem wordBallAchieve {r : ℕ} (a b : Fin r) (hab : a≠b) (g : Fin r → ℝ)
    (hg : ∀ i, 0≤g i) (hs : ∑ i,g i^2≤1) :
    let F := explicitFamily (r+1)
    ∃ A : Word r → Mat F.space,physical A ∧ reaches (fun i x => digit (x i)) A g ∧
      (∃ P : POVM (Word r) F.space,
        (∑ x, ev (P.effect x) (A x))=2/(Fintype.card (Word r) : ℝ)) ∧
      ∀ P : POVM (Word r) F.space,(∑ x,ev (P.effect x) (A x))≤2/(Fintype.card (Word r) : ℝ) := by
  classical
  let m := ({a,b} : Finset (Fin r))
  have hcard : m.card=2 := Finset.card_pair hab
  have hm (i : Fin r) : m≠{i} := by
    intro h
    rw [h,Finset.card_singleton] at hcard
    contradiction
  have nn (i : Fin (r+1)) : (augPar m i).Nonempty := by
    induction i using Fin.cases with
    | zero => exact ⟨a,by simp [augPar,m]⟩
    | succ i => exact ⟨i,by simp [augPar]⟩
  have ans := exactBall (fun i => parity (augPar m i)) g
    (fun i => parityBalanced _ (nn i)) (fun i x => paritySq _ x) (orthAug m hm)
    hg hs (Nat.cast_pos.mpr Fintype.card_pos)
  have e : (fun i : Fin r => parity (augPar m i.succ)) = fun i (x : Word r) => digit (x i) := by funext i x; simp [parity,augPar]
  rw [e] at ans
  exact ans

 
theorem wordWalshBound {r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (A : Word r → Mat H) (g : Fin r → ℝ) (hA : physical A)
    (hg : reaches (fun i x => digit (x i)) A g) :
    ∃ P : POVM (Word r) H, (1+∑ i,g i^2)/(Fintype.card (Word r) : ℝ)
      ≤ ∑ x, ev (P.effect x) (A x) := by
  classical
  let s := fun i => parity (augPar (∅ : Finset (Fin r)) i)
  let t : Fin (r+1) → ℝ := Fin.cases 1 g
  have tnorm : ∑ i,t i^2=1+∑ i,g i^2 := by
    rw [Fin.sum_univ_succ]; simp [t]
  have hobs : observable (1:Mat H) := by
    refine ⟨by simpa using (Matrix.PosSemidef.zero : (0:Mat H).PosSemidef),Matrix.PosSemidef.one.add Matrix.PosSemidef.one⟩
  have hscore : reaches s A t := by
    intro i
    induction i using Fin.cases with
    | zero =>
      have e (O : Mat H) : bias (s 0) A O = ∑ x, ev O (A x) := by simp [s, augPar,parity,bias]
      refine ⟨⟨1,hobs,?_⟩,?_⟩
      · rw [e]; exact hA.2
      · intro O hO
        rw [e]
        calc _ ≤ ∑ x, mass (A x) := Finset.sum_le_sum (fun x _ => ev_le_of_dom hO.1 (hA.1 x))
             _ = _ := hA.2
    | succ i =>
      have es : s i.succ = fun x : Word r => digit (x i) := by funext x; simp [s,augPar,parity]
      change (∃ O, observable O ∧ bias (s i.succ) A O = g i) ∧ _
      rw [es]
      exact hg i
  have ht0 : 0<∑ i,t i^2 := by rw [tnorm]; positivity
  obtain ⟨P,hP⟩ := scoreOptimalPOVM s A hA (orthAug ∅ (by intro i h; have := congrArg Finset.card h; simp at this)) t hscore ht0
     (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨P,tnorm ▸ hP⟩

 
theorem completeSelfDualSection {r : ℕ} (a b : Fin r) (hab : a≠b)
    (g : Fin r → ℝ) (hg : ∀ i,0≤g i) :
    (∑ i, g i^2 ≤ 1) ↔
    (∃ A : Word r → Mat (explicitFamily (r+1)).space, physical A ∧
      reaches (fun i x => digit (x i)) A g ∧
      (∃ P : POVM (Word r) (explicitFamily (r+1)).space,
        (∑ x,ev (P.effect x) (A x)) = 2/(Fintype.card (Word r) : ℝ)) ∧
      ∀ P : POVM (Word r) (explicitFamily (r+1)).space,
        (∑ x,ev (P.effect x) (A x)) ≤ 2/(Fintype.card (Word r) : ℝ)) := by
  constructor
  · exact wordBallAchieve a b hab g hg
  · rintro ⟨A,hA,hb,_,hmax⟩
    obtain ⟨P,hP⟩:= wordWalshBound A g hA hb
    have hn : (0:ℝ)<Fintype.card (Word r) := Nat.cast_pos.mpr Fintype.card_pos
    have h := (div_le_div_iff_of_pos_right hn).mp (hP.trans (hmax P))
    linarith

#print axioms wordWalshBound
#print axioms completeSelfDualSection
#print axioms wordBallAchieve
end WordDecisions
