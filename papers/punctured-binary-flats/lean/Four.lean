import Cube
/- Nonsymmetric four-direction inequality. No distinctness assumptions
   on the direction functions. The same works in a restricted 4-flat. -/
namespace Flats
open CubeEntropy
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω ι : Type}
local infixl:65 " ⊞ " => plus

namespace Law
variable (p : Law Ω K) (L : Log K)
variable {X B C : StringVar Ω ι}

theorem copy_ineq (hb : Determines X B) (hc : Determines X C) :
    three (p.H L X) + E (p.H L) X B C ≤ twice (p.H L (pair B C)) +
      (p.H L (X ⊞ B) + twice (S (p.H L) X B C)) := by
  let D := pair B C
  let q : {T : Type} → (Twins D → T) → K := (p.twinLaw D).H L
  have h := copy_bound ((p.twinLaw D).shannon L) (p.copy L hb hc)
  change three (q (X ∘ fst)) + q ((pair B (X ⊞ C)) ∘ fst) ≤
    twice (q (D ∘ fst)) + (q ((X ⊞ B) ∘ fst) +
    twice (q ((X ⊞ C) ∘ fst) + q ((X ⊞ C ⊞ B) ∘ fst))) at h
  dsimp only [q] at h
  simp only [p.H1] at h
  exact h

end Law

section Generic
variable {H : {T : Type} → (Ω → T) → K}
def obs (X B C D : StringVar Ω ι) := pair (pair B C) (X ⊞ D)
theorem xor_triple (X D T : StringVar Ω ι) :
    (X ⊞ D) ⊞ (X ⊞ T) ⊞ (X ⊞ (D ⊞ T)) = X := by
  funext u j
  simp only [plus]
  cases X u j <;> cases D u j <;> cases T u j <;> decide

theorem triple (s : Shannon H) (X B C D T : StringVar Ω ι) :
    H X + twice (H (pair B C)) ≤
      H (obs X B C D) + H (obs X B C T) + H (obs X B C (D ⊞ T)) := by
  let A := obs X B C D
  let A' := obs X B C T
  let J := obs X B C (D ⊞ T)
  have h1 := s.shared A A' (pair B C) (fun _ _ e => (Prod.mk.inj e).1)
    (fun _ _ e => (Prod.mk.inj e).1)
  have h2 : H X + H (pair B C) ≤ H (pair A A') + H J := by
    apply common s
    · intro u v e
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      obtain ⟨e3,e4⟩ := Prod.mk.inj e1
      have q := sum_eq (A:=X ⊞ D) (B:=X ⊞ T) (u:=u) (v:=v)
        (Prod.mk.inj e3).2 (Prod.mk.inj e4).2
      have r := sum_eq (B:=X ⊞ (D ⊞ T)) q (Prod.mk.inj e2).2
      rwa [xor_triple] at r
    · exact fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).1).1
    · exact fun _ _ e => (Prod.mk.inj e).1
  apply le_of_add_le_add_left (a:= H (pair A A'))
  apply rearrange (add_le_add h1 h2) <;> simp only [twice, A,A',J] <;> ac_rfl

theorem cross4 (s : Shannon H) (X B C D : StringVar Ω ι) :
    H (obs X B C D) + H B ≤ E H X B D + E H X B (C ⊞ D) := by
  apply common s
  · intro u v e
    obtain ⟨l,r⟩ := Prod.mk.inj e
    obtain ⟨hb,hd⟩ := Prod.mk.inj l
    have he : X ⊞ (C ⊞ D) = X ⊞ D ⊞ C := by
      rw [swap_tail X D C]
      funext w n
      simp only [plus,Bool.xor_assoc]
    have hcd : (X ⊞ (C ⊞ D)) u = (X ⊞ (C ⊞ D)) v := (Prod.mk.inj r).2
    rw [he] at hcd
    exact Prod.ext (Prod.ext hb (peel (A:=X ⊞ D) (B:=C) (u:=u) (v:=v) hd hcd)) hd
  · exact fun _ _ e => (Prod.mk.inj e).1
  · exact fun _ _ e => (Prod.mk.inj e).1

end Generic

namespace Law
variable (p : Law Ω K) (L : Log K)
variable {X B C : StringVar Ω ι}

theorem seven_local (hb : Determines X B) (hc : Determines X C) (D T : StringVar Ω ι) :
    seven (p.H L X) + E (p.H L) X B C ≤
      four (p.H L (X ⊞ B)) + twice (S (p.H L) X B C) +
      (E (p.H L) X B D + E (p.H L) X B (C ⊞ D)) +
      (E (p.H L) X B T + E (p.H L) X B (C ⊞ T)) +
      (E (p.H L) X B (D ⊞ T) + E (p.H L) X B (C ⊞ (D ⊞ T))) := by
  have s := p.shannon L
  have h := add_le_add (add_le_add (p.copy_ineq L hb hc) (triple s X B C D T))
    (add_le_add (add3 (anchor_bound s X B)) (add_le_add
      (add_le_add (cross4 s X B C D) (cross4 s X B C T)) (cross4 s X B C (D ⊞ T))))
  apply le_of_add_le_add_left (a:=twice (p.H L (pair B C)) + three (p.H L B) +
    p.H L (obs X B C D) + p.H L (obs X B C T) + p.H L (obs X B C (D ⊞ T)))
  apply rearrange h <;> simp only [seven,five,three,four,twice] <;> ac_rfl


def cloud (f : StringVar Ω ι → K) (B C D T : StringVar Ω ι) :=
    f B + (f C + f (C ⊞ B)) + (f D + f (D ⊞ B)) +
    (f T + f (T ⊞ B)) + (f (C ⊞ D) + f ((C ⊞ D) ⊞ B)) +
    (f (C ⊞ T) + f ((C ⊞ T) ⊞ B)) + (f (D ⊞ T) + f ((D ⊞ T) ⊞ B)) +
    (f (C ⊞ (D ⊞ T)) + f ((C ⊞ (D ⊞ T)) ⊞ B))

theorem twice_reflect {x y : K} (h : twice x ≤ twice y) : x ≤ y := by
  rcases le_total x y with hxy|hyx
  · exact hxy
  · exact le_of_add_le_add_left (a:=y) (le_trans (add_le_add hyx (le_refl x)) h)

set_option maxHeartbeats 1500000 in
theorem four_row {D : StringVar Ω ι} (hb : Determines X B) (hc : Determines X C)
    (hd : Determines X D) (T : StringVar Ω ι) :
    seven (p.H L X) ≤ three (p.H L (X ⊞ B)) +
      cloud (fun W => p.H L (X ⊞ W)) B C D T := by
  have r1 := p.seven_local L hb hc D T
  have r2 := p.seven_local L hb hd C T
  have comm : D ⊞ C = C ⊞ D := by funext u j; simp only [plus,Bool.xor_comm]
  have sw : D ⊞ (C ⊞ T) = C ⊞ (D ⊞ T) := by
    funext u j
    simp only [plus, ← Bool.xor_assoc, Bool.xor_comm (D u j) (C u j)]
  rw [comm,sw] at r2
  have s := p.shannon L
  have d W := direction_bound s X B W
  have h := add_le_add (add_le_add r1 r2)
    (add2 (add_le_add (add_le_add (d T) (d (C ⊞ D))) (add_le_add
      (d (C ⊞ T)) (add_le_add (d (D ⊞ T)) (d (C ⊞ (D ⊞ T)))))))
  apply twice_reflect
  let e := E (p.H L) X B
  apply le_of_add_le_add_left (a:= e C + e D +
    twice (e T + e (C ⊞ D) + e (C ⊞ T) + e (D ⊞ T) + e (C ⊞ (D ⊞ T))))
  have assoc (a b c : StringVar Ω ι) : a ⊞ b ⊞ c = a ⊞ (b ⊞ c) := by
    funext u j; simp only [plus,Bool.xor_assoc]
  apply rearrange h <;> simp only [e,cloud,S,three,four,twice,assoc] <;> ac_rfl

#print axioms seven_local
#print axioms four_row
end Law

abbrev V4 := Fin 16
def dx4 (i j : V4) : V4 := ⟨(i.val ^^^ j.val) % 16, Nat.mod_lt _ (by decide)⟩
def total15 (a : V4 → K) :=
  a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 + a 9 + a 10 + a 11 + a 12 + a 13 + a 14 + a 15

def sumRow (f : V4 → K) (b c d t : V4) :=
    f b + (f c + f (dx4 c b)) + (f d + f (dx4 d b)) +
    (f t + f (dx4 t b)) + (f (dx4 c d) + f (dx4 (dx4 c d) b)) +
    (f (dx4 c t) + f (dx4 (dx4 c t) b)) + (f (dx4 d t) + f (dx4 (dx4 d t) b)) +
    (f (dx4 c (dx4 d t)) + f (dx4 (dx4 c (dx4 d t)) b))

def six (x : K) := twice (three x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem total_plus (f g : V4 → K) :
    total15 (fun i => f i + g i) = total15 f + total15 g := by
  simp only [total15]
  ac_rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem total_const (x : K) : total15 (fun _ => x) = fifteen x := by
  simp only [total15,fifteen,five,three,twice]
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem four_average (h : K) (f : V4 → K)
    (hh : ∀ i, i ≠ (0 : V4) → seven h ≤ three (f i) + total15 f) :
    thirtyFive h ≤ six (total15 f) := by
  have a : total15 (fun _ => seven h) ≤ total15 (fun i => three (f i) + total15 f) := by
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hh 1 (by decide)) (hh 2 (by decide))) (hh 3 (by decide))) (hh 4 (by decide))) (hh 5 (by decide))) (hh 6 (by decide))) (hh 7 (by decide))) (hh 8 (by decide))) (hh 9 (by decide))) (hh 10 (by decide))) (hh 11 (by decide))) (hh 12 (by decide))) (hh 13 (by decide))) (hh 14 (by decide))) (hh 15 (by decide)))
  rw [total_const,total_plus,total_const] at a
  have t : total15 (fun i => three (f i)) = three (total15 f) := by
    unfold three
    rw [total_plus,total_plus]
  rw [t] at a
  apply triple_reflect le_total
  apply rearrange a
  · simp only [thirtyFive,fifteen,seven,five,three,twice]
    ac_rfl
  · unfold six fifteen five three twice
    ac_rfl

namespace Law
variable (p : Law Ω K) (L : Log K)
variable {X : StringVar Ω ι} {U : V4 → StringVar Ω ι}

def data4 (X : StringVar Ω ι) (U : V4 → StringVar Ω ι) (i : V4) := p.H L (X ⊞ U i)
theorem named (lin : ∀ i j, U (dx4 i j) = U i ⊞ U j) (det : ∀ i, Determines X (U i))
    (b c d t : V4) (permutation : ∀ f : V4 → K, sumRow f b c d t = total15 f) :
    seven (p.H L X) ≤ three (p.data4 L X U b) + total15 (p.data4 L X U) := by
  rw [← permutation]
  have h := p.four_row L (det b) (det c) (det d) (U t)
  simp only [data4, sumRow, lin]
  exact h

set_option maxHeartbeats 2500000 in
theorem entropy_four (lin : ∀ i j, U (dx4 i j) = U i ⊞ U j) (det : ∀ i, Determines X (U i)) :
    thirtyFive (p.H L X) ≤ six (total15 (p.data4 L X U)) := by
  apply four_average
  rintro ⟨i,hi⟩ h
  have hei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hei with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (h rfl)
  · apply p.named L lin det 1 2 4 8
    intro f
    change f 1 + (f 2 + f 3) + (f 4 + f 5) + (f 8 + f 9) + (f 6 + f 7) + (f 10 + f 11) + (f 12 + f 13) + (f 14 + f 15) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 2 1 4 8
    intro f
    change f 2 + (f 1 + f 3) + (f 4 + f 6) + (f 8 + f 10) + (f 5 + f 7) + (f 9 + f 11) + (f 12 + f 14) + (f 13 + f 15) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 3 2 4 8
    intro f
    change f 3 + (f 2 + f 1) + (f 4 + f 7) + (f 8 + f 11) + (f 6 + f 5) + (f 10 + f 9) + (f 12 + f 15) + (f 14 + f 13) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 4 1 2 8
    intro f
    change f 4 + (f 1 + f 5) + (f 2 + f 6) + (f 8 + f 12) + (f 3 + f 7) + (f 9 + f 13) + (f 10 + f 14) + (f 11 + f 15) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 5 2 4 8
    intro f
    change f 5 + (f 2 + f 7) + (f 4 + f 1) + (f 8 + f 13) + (f 6 + f 3) + (f 10 + f 15) + (f 12 + f 9) + (f 14 + f 11) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 6 1 4 8
    intro f
    change f 6 + (f 1 + f 7) + (f 4 + f 2) + (f 8 + f 14) + (f 5 + f 3) + (f 9 + f 15) + (f 12 + f 10) + (f 13 + f 11) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 7 2 4 8
    intro f
    change f 7 + (f 2 + f 5) + (f 4 + f 3) + (f 8 + f 15) + (f 6 + f 1) + (f 10 + f 13) + (f 12 + f 11) + (f 14 + f 9) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 8 1 2 4
    intro f
    change f 8 + (f 1 + f 9) + (f 2 + f 10) + (f 4 + f 12) + (f 3 + f 11) + (f 5 + f 13) + (f 6 + f 14) + (f 7 + f 15) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 9 2 4 8
    intro f
    change f 9 + (f 2 + f 11) + (f 4 + f 13) + (f 8 + f 1) + (f 6 + f 15) + (f 10 + f 3) + (f 12 + f 5) + (f 14 + f 7) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 10 1 4 8
    intro f
    change f 10 + (f 1 + f 11) + (f 4 + f 14) + (f 8 + f 2) + (f 5 + f 15) + (f 9 + f 3) + (f 12 + f 6) + (f 13 + f 7) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 11 2 4 8
    intro f
    change f 11 + (f 2 + f 9) + (f 4 + f 15) + (f 8 + f 3) + (f 6 + f 13) + (f 10 + f 1) + (f 12 + f 7) + (f 14 + f 5) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 12 1 2 8
    intro f
    change f 12 + (f 1 + f 13) + (f 2 + f 14) + (f 8 + f 4) + (f 3 + f 15) + (f 9 + f 5) + (f 10 + f 6) + (f 11 + f 7) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 13 2 4 8
    intro f
    change f 13 + (f 2 + f 15) + (f 4 + f 9) + (f 8 + f 5) + (f 6 + f 11) + (f 10 + f 7) + (f 12 + f 1) + (f 14 + f 3) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 14 1 4 8
    intro f
    change f 14 + (f 1 + f 15) + (f 4 + f 10) + (f 8 + f 6) + (f 5 + f 11) + (f 9 + f 7) + (f 12 + f 2) + (f 13 + f 3) = total15 f
    unfold total15
    ac_rfl
  · apply p.named L lin det 15 2 4 8
    intro f
    change f 15 + (f 2 + f 13) + (f 4 + f 11) + (f 8 + f 7) + (f 6 + f 9) + (f 10 + f 5) + (f 12 + f 3) + (f 14 + f 1) = total15 f
    unfold total15
    ac_rfl

#print axioms entropy_four
end Law

theorem four_list (L : Log K) (w : Ω → K) (xs : List Ω)
    (pos : ∀ x, 0 < w x) (full : ∀ x, x ∈ xs)
    (norm : weigh w xs (fun _ => 1) = 1)
    (X : StringVar Ω ι) (U : V4 → StringVar Ω ι)
    (lin : ∀ i j, U (dx4 i j) = U i ⊞ U j) (det : ∀ i, Determines X (U i)) :
    thirtyFive (info L w xs X) ≤ six (total15 (fun i => info L w xs (X ⊞ U i))) :=
  (fromList w xs pos full norm).entropy_four L lin det

#print axioms four_list
end
end Flats
