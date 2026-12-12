import Coupling

/- This file joins the probability proof to the imported XOR/coset argument.
   Different pairs may use different sample spaces. The last coset summation
   below adapts the enumeration from the earlier Entropy.lean. -/
namespace Flats
open CubeEntropy
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω ι : Type}
local infixl:65 " ⊞ " => plus

namespace Law
variable (p : Law Ω K) (L : Log K)
variable {X B C : StringVar Ω ι}

theorem copy (hb : Determines X B) (hc : Determines X C) :
    Copy ((p.twinLaw (pair B C)).H L) (X ∘ fst) (X ∘ snd) (B ∘ fst) (C ∘ fst) := by
  let D := pair B C
  have eb : (B ∘ (fst (D:=D))) = B ∘ snd := funext (fun z => (Prod.mk.inj (agree z)).1)
  have ec : (C ∘ (fst (D:=D))) = C ∘ snd := funext (fun z => (Prod.mk.inj (agree z)).2)
  have hd : Determines X D := fun x y e => Prod.ext (hb x y e) (hc x y e)
  constructor
  · exact fun _ _ h => hb _ _ h
  · exact fun _ _ h => hc _ _ h
  · rw [eb]
    exact fun _ _ h => hb _ _ h
  · change (p.twinLaw D).H L (pair (X ∘ fst) (X ∘ snd)) + (p.twinLaw D).H L (D ∘ fst)
      = twice ((p.twinLaw D).H L (X ∘ fst))
    rw [p.H1,p.H1]
    exact p.joint_entropy L hd hd
  · have h : (X ∘ snd (D:=D)) ⊞ (C ∘ fst) = (X ⊞ C) ∘ snd := by rw [ec]; rfl
    rw [h,p.H2]
    exact (p.H1 D L (X ⊞ C)).symm
  · have h : (X ∘ snd (D:=D)) ⊞ (C ∘ fst) ⊞ (B ∘ fst) = (X ⊞ C ⊞ B) ∘ snd := by
      rw [ec,eb]; rfl
    rw [h,p.H2]
    exact (p.H1 D L (X ⊞ C ⊞ B)).symm

theorem coset (hb : Determines X B) (hc : Determines X C) (W : StringVar Ω ι) :
    five (p.H L X) + E (p.H L) X B C ≤ three (p.H L (X ⊞ B)) + twice (S (p.H L) X B C) +
    twice (E (p.H L) X B W + E (p.H L) X B (C ⊞ W)) := by
  let D := pair B C
  let q : {T : Type} → (Twins D → T) → K := (p.twinLaw D).H L
  have h := coset_bound ((p.twinLaw D).shannon L) (p.copy L hb hc) (W ∘ fst)
  change five (q (X ∘ fst)) + q ((pair B (X ⊞ C)) ∘ fst) ≤
    three (q ((X ⊞ B) ∘ fst)) +
    twice (q ((X ⊞ C) ∘ fst) + q ((X ⊞ C ⊞ B) ∘ fst)) +
    twice (q ((pair B (X ⊞ W)) ∘ fst) + q ((pair B (X ⊞ (C ⊞ W))) ∘ fst)) at h
  dsimp only [q] at h
  simp only [p.H1] at h
  exact h

end Law

variable (p : Law Ω K) (L : Log K)
variable {X : StringVar Ω ι} {U : Dir → StringVar Ω ι}

theorem mkRow (lin : ∀ i j, U (dx i j) = U i ⊞ U j)
    (det : ∀ i, Determines X (U i))
    (i j k l : Dir) (_hi : i ≠ 0) (_hj : j ≠ 0) (_hne : i ≠ j) (sum : dx j k = l) :
    five (p.H L X) + E (p.H L) X (U i) (U j) ≤
      three (p.H L (X ⊞ U i)) + twice (S (p.H L) X (U i) (U j)) +
      twice (E (p.H L) X (U i) (U k) + E (p.H L) X (U i) (U l)) := by
  have h := p.coset L (det i) (det j) (U k)
  rw [← lin j k,sum] at h
  exact h

theorem rowAux (lin : ∀ i j, U (dx i j) = U i ⊞ U j)
    (det : ∀ i, Determines X (U i))
    (i j k l : Dir) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : dx j k = l) (hkj : dx k j = l) (hlj : dx l j = k) :
    fifteen (p.H L X) ≤ five (entropyAt (p.H L) X U i +
      (entropyAt (p.H L) X U j + entropyAt (p.H L) X U (dx j i)) +
      (entropyAt (p.H L) X U k + entropyAt (p.H L) X U (dx k i)) +
      (entropyAt (p.H L) X U l + entropyAt (p.H L) X U (dx l i))) + four (entropyAt (p.H L) X U i) := by
  have pack := coset_algebra
    (mkRow p L lin det i j k l hi hj hij hjk)
    (mkRow p L lin det i k j l hi hk hik hkj)
    (mkRow p L lin det i l j k hi hl hil hlj)
    (direction_bound (p.shannon L) X (U i) (U j))
    (direction_bound (p.shannon L) X (U i) (U k))
    (direction_bound (p.shannon L) X (U i) (U l))
  unfold entropyAt
  rw [lin j i,lin k i,lin l i]
  have assoc (a b c : StringVar Ω ι) : a ⊞ (b ⊞ c) = a ⊞ b ⊞ c := by
    funext w n
    simp only [plus,Bool.xor_assoc]
  rw [assoc X (U j) (U i),assoc X (U k) (U i),assoc X (U l) (U i)]
  exact pack

theorem row (lin : ∀ i j, U (dx i j) = U i ⊞ U j)
    (det : ∀ i, Determines X (U i))
    (i j k l : Dir) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : dx j k = l) (hkj : dx k j = l) (hlj : dx l j = k)
    (enum : ∀ a : Dir → K, a i + (a j + a (dx j i)) + (a k + a (dx k i)) +
      (a l + a (dx l i)) = total7 a) :
    fifteen (p.H L X) ≤ five (total7 (entropyAt (p.H L) X U)) + four (entropyAt (p.H L) X U i) := by
  have h := rowAux p L lin det i j k l hi hj hk hl hij hik hil hjk hkj hlj
  rw [enum] at h
  exact h

/-- The finite-law bound 35 H(X) ≤ 13 Σ_{v≠0} H(X+U_v).
With a the mean over seven nonzero directions this is 5 H(X) ≤ 13 a.
The direction sums and the coset enumeration are included in the proof. -/
theorem cube_law (lin : ∀ i j, U (dx i j) = U i ⊞ U j)
    (det : ∀ i, Determines X (U i))
    :
    thirtyFive (p.H L X) ≤ thirteen (total7 (entropyAt (p.H L) X U)) := by
  apply seven_rows le_total
  · apply row p L lin det 1 2 4 6 <;> try decide
    intro a
    change a 1 + (a 2 + a 3) + (a 4 + a 5) + (a 6 + a 7) = total7 a
    unfold total7
    ac_rfl
  · apply row p L lin det 2 1 4 5 <;> try decide
    intro a
    change a 2 + (a 1 + a 3) + (a 4 + a 6) + (a 5 + a 7) = total7 a
    unfold total7
    ac_rfl
  · apply row p L lin det 3 1 4 5 <;> try decide
    intro a
    change a 3 + (a 1 + a 2) + (a 4 + a 7) + (a 5 + a 6) = total7 a
    unfold total7
    ac_rfl
  · apply row p L lin det 4 1 2 3 <;> try decide
    intro a
    change a 4 + (a 1 + a 5) + (a 2 + a 6) + (a 3 + a 7) = total7 a
    unfold total7
    ac_rfl
  · apply row p L lin det 5 1 2 3 <;> try decide
    intro a
    change a 5 + (a 1 + a 4) + (a 2 + a 7) + (a 3 + a 6) = total7 a
    unfold total7
    ac_rfl
  · apply row p L lin det 6 1 2 3 <;> try decide
    intro a
    change a 6 + (a 1 + a 7) + (a 2 + a 4) + (a 3 + a 5) = total7 a
    unfold total7
    ac_rfl
  · apply row p L lin det 7 1 2 3 <;> try decide
    intro a
    change a 7 + (a 1 + a 6) + (a 2 + a 5) + (a 3 + a 4) = total7 a
    unfold total7
    ac_rfl


def info {α : Type} (w : Ω → K) (xs : List Ω) (A : Ω → α) : K :=
    weigh w xs (fun x => -L.val (weigh w xs (Law.hit A x)))

/-- Three directions for ordinary finite lists with positive normalized weights.
The list may contain repetitions. Class probabilities in 'info' are list sums.
The only hypotheses on log are the two elementary scalar laws in Log. -/
theorem cube_list (w : Ω → K) (xs : List Ω)
    (pos : ∀ x, 0 < w x) (full : ∀ x, x ∈ xs)
    (norm : weigh w xs (fun _ => 1) = 1)
    (lin : ∀ i j, U (dx i j) = U i ⊞ U j) (det : ∀ i, Determines X (U i)) :
    thirtyFive (info L w xs X) ≤ thirteen (total7 (fun i => info L w xs (X ⊞ U i))) :=
  cube_law (fromList w xs pos full norm) L lin det

#print axioms Law.copy
#print axioms Law.coset
#print axioms cube_law
#print axioms cube_list
end
end Flats
