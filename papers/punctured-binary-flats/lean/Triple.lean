import Four
namespace Flats
open CubeEntropy
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω ι : Type}
local infixl:65 " ⊞ " => plus
section Generic
variable {H : {T : Type} → (Ω → T) → K}

theorem xy_lower (s : Shannon H) (X X' B C : StringVar Ω ι)
    (hC : Determines X C) :
    H (pair X X') + H (X ⊞ X' ⊞ C) ≤ H (pair B (X ⊞ X' ⊞ C)) + H (tupleP X X' C B) := by
  apply common s
  · intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨hb,hz⟩ := Prod.mk.inj h1
    have hh : (X ⊞ B) x = (X ⊞ B) y := (Prod.mk.inj h2).1
    have hx := strip (A:=X) (B:=B) (u:=x) (v:=y) hb hh
    have hh' := strip (A:=X ⊞ X') (B:=C) (u:=x) (v:=y) (hC _ _ hx) hz
    exact Prod.ext hx (peel (A:=X) (B:=X') (u:=x) (v:=y) hx hh')
  · exact fun _ _ h => (Prod.mk.inj h).2
  · exact p_shared X X' C B

theorem triple_P (s : Shannon H) (X X' B C D : StringVar Ω ι) :
    H (pair B (tupleP X X' C D)) + H (X ⊞ X' ⊞ C) ≤
      H (tupleP X X' C D) + H (tupleP X X' C (D ⊞ B)) := by
  apply common s
  · intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have hd : (X ⊞ D) x = (X ⊞ D) y := (Prod.mk.inj h1).1
    have he : (X ⊞ (D ⊞ B)) x = (X ⊞ (D ⊞ B)) y := (Prod.mk.inj h2).1
    have eq : X ⊞ (D ⊞ B) = X ⊞ D ⊞ B := by funext u j; simp [plus, Bool.xor_assoc]
    rw [eq] at he
    exact Prod.ext (peel (A:=X ⊞ D) (B:=B) (u:=x) (v:=y) hd he) h1
  · exact p_shared _ _ _ _
  · exact p_shared _ _ _ _

theorem triple_Q (s : Shannon H) (X X' B C D : StringVar Ω ι) :
    H (pair B (tupleQ X X' C D)) + H (X ⊞ X' ⊞ C) ≤
      H (tupleQ X X' C D) + H (tupleQ X X' C (D ⊞ B)) := by
  apply common s
  · intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have hd : (X' ⊞ D) x = (X' ⊞ D) y := (Prod.mk.inj h1).2
    have he : (X' ⊞ (D ⊞ B)) x = (X' ⊞ (D ⊞ B)) y := (Prod.mk.inj h2).2
    have eq : X' ⊞ (D ⊞ B) = X' ⊞ D ⊞ B := by funext u j; simp [plus, Bool.xor_assoc]
    rw [eq] at he
    exact Prod.ext (peel (A:=X' ⊞ D) (B:=B) (u:=x) (v:=y) hd he) h1
  · exact q_shared _ _ _ _
  · exact q_shared _ _ _ _

theorem triple_R (s : Shannon H) (X X' B C D : StringVar Ω ι) :
    H (pair B (tupleR X X' C D)) + H (pair B (X ⊞ X' ⊞ C)) ≤
      H (pair B (tupleP X X' C D)) + H (pair B (tupleQ X X' C D)) := by
  apply common s
  · intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.mk.inj h1).1 (recover_r X X' C D x y
      (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2))
  · intro x y h
    exact Prod.ext (Prod.mk.inj h).1 (p_shared X X' C D x y (Prod.mk.inj h).2)
  · intro x y h
    exact Prod.ext (Prod.mk.inj h).1 (q_shared X X' C D x y (Prod.mk.inj h).2)

theorem joint_R (s : Shannon H) (X X' B C D : StringVar Ω ι)
    (hB : Determines X B) (hC : Determines X C) (hD : Determines X D) :
    H (pair X X') + H (obs X B C D) ≤ H X + H (pair B (tupleR X X' C D)) := by
  apply common s
  · intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact recover_pair X X' C D hD x y (Prod.ext h1 (Prod.mk.inj h2).2)
  · intro x y h
    exact Prod.ext (Prod.ext (hB _ _ h) (hC _ _ h)) (sum_eq h (hD _ _ h))
  · intro x y h
    obtain ⟨hb,r⟩ := Prod.mk.inj h
    obtain ⟨hx,hc⟩ := Prod.mk.inj r
    exact Prod.ext (Prod.ext hb hc) (Prod.mk.inj hx).1

end Generic


section Generic
variable {H : {T : Type} → (Ω → T) → K}
set_option maxHeartbeats 600000 in
theorem raw (s : Shannon H) (X X' B C D : StringVar Ω ι)
    (hB : Determines X B) (hC : Determines X C) (hD : Determines X D)
    (hC' : Determines X' C) :
    five (H (pair X X')) + H (obs X B C D) ≤ H X + three (H (X ⊞ C)) +
      H (tupleP X X' C B) + H (tupleP X X' C D) + H (tupleP X X' C (D ⊞ B)) +
      H (tupleQ X X' C D) + H (tupleQ X X' C (D ⊞ B)) := by
  have hz := joint s _ _ _ (recover_xx' X X' C hC')
  have h := add_le_add (add3 hz) (add_le_add (xy_lower s X X' B C hC)
    (add_le_add (add_le_add (triple_P s X X' B C D) (triple_Q s X X' B C D))
      (add_le_add (triple_R s X X' B C D) (joint_R s X X' B C D hB hC hD))))
  apply le_of_add_le_add_left (a:=three (H (X ⊞ X' ⊞ C)) + H (pair B (X ⊞ X' ⊞ C)) +
    H (pair B (tupleP X X' C D)) + H (pair B (tupleQ X X' C D)) +
    H (pair B (tupleR X X' C D)))
  apply rearrange h <;> simp only [five,three,twice] <;> ac_rfl
end Generic

namespace Law
variable (p : Law Ω K) (L : Log K)
variable {X B C D : StringVar Ω ι}
local notation "f₁" => Law.fst
local notation "f₂" => Law.snd

theorem boundP {A : Ω → ι → Bool} {J : Ω → (ι → Bool) × (ι → Bool) × (ι → Bool)}
    (hA : Determines J A) (hC : Determines J C) (X : StringVar Ω ι) :
    (p.twinLaw J).H L (tupleP (X ∘ f₁) (X ∘ f₂) (C ∘ f₁) (A ∘ f₁)) ≤
      S (p.H L) X C A := by
  have h := ((p.twinLaw J).shannon L).subadd ((X ⊞ A) ∘ f₁) ((X ⊞ A ⊞ C) ∘ f₂)
  rw [p.H1,p.H2] at h
  have e : (X ∘ snd (D:=J)) ⊞ (A ∘ f₁) ⊞ (C ∘ f₁) = (X ⊞ A ⊞ C) ∘ f₂ := by
    funext z
    funext i
    simp only [plus,Function.comp_apply,hA _ _ (agree z),hC _ _ (agree z)]
  unfold tupleP
  rw [e]
  exact h

theorem boundQ {A : Ω → ι → Bool} {J : Ω → (ι → Bool) × (ι → Bool) × (ι → Bool)}
    (hA : Determines J A) (X C : StringVar Ω ι) :
    (p.twinLaw J).H L (tupleQ (X ∘ f₁) (X ∘ f₂) (C ∘ f₁) (A ∘ f₁)) ≤
      S (p.H L) X C A := by
  have h := ((p.twinLaw J).shannon L).subadd ((X ⊞ A ⊞ C) ∘ f₁) ((X ⊞ A) ∘ f₂)
  rw [p.H1,p.H2,add_comm] at h
  have e : (X ∘ snd (D:=J)) ⊞ (A ∘ f₁) = (X ⊞ A) ∘ f₂ := by
    funext z i
    simp only [plus,Function.comp_apply,hA _ _ (agree z)]
  unfold tupleQ
  rw [e]
  exact h


def offsets (B C D : StringVar Ω ι) := pair B (pair C D)

set_option maxHeartbeats 750000 in
theorem triple_copy (hb : Determines X B) (hc : Determines X C) (hd : Determines X D) :
    five (twice (p.H L X)) + p.H L (obs X B C D) ≤
      p.H L X + five (p.H L (offsets B C D)) + three (p.H L (X ⊞ C)) +
      S (p.H L) X C B + twice (S (p.H L) X C D + S (p.H L) X C (D ⊞ B)) := by
  let J := offsets B C D
  let q := p.twinLaw J
  have k : Determines X J := fun x y e => Prod.ext (hb x y e) (Prod.ext (hc x y e) (hd x y e))
  have jb : Determines J B := fun _ _ e => (Prod.mk.inj e).1
  have jc : Determines J C := fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1
  have jd : Determines J D := fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2
  have jdb : Determines J (D ⊞ B) := fun x y e => sum_eq (jd x y e) (jb x y e)
  have cp : Determines (X ∘ snd (D:=J)) (C ∘ f₁) := by
    intro x y e
    exact (jc _ _ (agree x)).trans ((hc _ _ e).trans (jc _ _ (agree y).symm))
  have h := raw (q.shannon L) (X ∘ f₁) (X ∘ f₂) (B ∘ f₁) (C ∘ f₁) (D ∘ f₁)
    (fun _ _ e => hb _ _ e) (fun _ _ e => hc _ _ e) (fun _ _ e => hd _ _ e) cp
  have h' := le_trans h (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (le_refl _) (p.boundP L jb jc X)) (p.boundP L jd jc X)) (p.boundP L jdb jc X))
    (p.boundQ L jd X C)) (p.boundQ L jdb X C))
  have he : q.H L (pair (X ∘ f₁) (X ∘ f₂)) + p.H L J = twice (p.H L X) :=
    p.joint_entropy L k k
  rw [← he]
  have ho : q.H L (obs (X ∘ f₁) (B ∘ f₁) (C ∘ f₁) (D ∘ f₁)) =
      p.H L (obs X B C D) := p.H1 J L (obs X B C D)
  have hy : q.H L ((X ∘ f₁) ⊞ (C ∘ f₁)) = p.H L (X ⊞ C) := p.H1 J L (X ⊞ C)
  rw [ho,hy] at h'
  have hx : q.H L (X ∘ f₁) = p.H L X := p.H1 J L X
  rw [hx] at h'
  apply rearrange (add_le_add h' (le_refl (five (p.H L J)))) <;>
    simp only [J, five,three,twice] <;> ac_rfl

#print axioms triple_copy


theorem cross5 (X B C D T : StringVar Ω ι) :
    p.H L (offsets B C D) + p.H L (pair B C) ≤
      p.H L (obs X B C T) + p.H L (obs X B C (D ⊞ T)) := by
  apply common (p.shannon L)
  · intro x y e
    obtain ⟨l,r⟩ := Prod.mk.inj e
    obtain ⟨hbc,ht⟩ := Prod.mk.inj l
    obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
    have he : X ⊞ (D ⊞ T) = X ⊞ T ⊞ D := by
      rw [swap_tail X T D]
      funext w n
      simp only [plus,Bool.xor_assoc]
    have hdt : (X ⊞ (D ⊞ T)) x = (X ⊞ (D ⊞ T)) y := (Prod.mk.inj r).2
    rw [he] at hdt
    exact Prod.ext hb (Prod.ext hc (peel (A:=X ⊞ T) (B:=D) (u:=x) (v:=y) ht hdt))
  · exact fun _ _ e => (Prod.mk.inj e).1
  · exact fun _ _ e => (Prod.mk.inj e).1

def nine (x : K) := three (three x)
def thirtyOne (x : K) := twice (fifteen x) + x
def fiftyOne (x : K) := three (fifteen x + twice x)
def sixtyNine (x : K) := four (fifteen x) + nine x
def oneThirtyOne (x : K) := twice (five (thirteen x)) + x

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem triple_numbers {h a b u w e g : K}
    (anchor : h ≤ b+a)
    (pairCap : e ≤ twice a)
    (cross : g+b ≤ twice e)
    (cross' : w+u ≤ twice g)
    (two : three h + e ≤ twice u + five a)
    (threeC : five (twice h) + g ≤ h + five w + thirteen a) :
    fiftyOne h ≤ oneThirtyOne a := by
  have times5 {x y : K} (hxy : x ≤ y) : five x ≤ five y := add_le_add (add3 hxy) (add2 hxy)
  have times9 {x y : K} (hxy : x ≤ y) : nine x ≤ nine y := add3 (add3 hxy)
  have h1 : nine h + five u ≤ nine g + thirteen a := by
    apply le_of_add_le_add_left (a:=h+g+five w)
    apply rearrange (add_le_add threeC (times5 cross')) <;>
      simp only [nine,five,three,twice] <;> ac_rfl
  have h2 : twice (nine h) + five u ≤ twice (nine e) + (thirteen a + nine a) := by
    apply le_of_add_le_add_left (a:=nine b+nine g)
    apply rearrange (add_le_add h1 (times9 (add_le_add cross anchor))) <;>
      simp only [nine,three,twice] <;> ac_rfl
  have h3 : fiftyOne h ≤ thirtyOne e + sixtyNine a := by
    apply le_of_add_le_add_left (a:= twice (five u) + five e)
    apply rearrange (add_le_add (add2 h2) (times5 two)) <;>
      simp only [fiftyOne,thirtyOne,sixtyNine,nine,four,fifteen,thirteen,five,three,twice] <;> ac_rfl
  have h4 : thirtyOne e ≤ thirtyOne (twice a) := add_le_add (add2 (add3 (times5 pairCap))) pairCap
  apply le_trans h3
  apply rearrange (add_le_add h4 (le_refl (sixtyNine a)))
  · rfl
  · simp only [oneThirtyOne,thirtyOne,sixtyNine,nine,four,fifteen,thirteen,five,three,twice]
    ac_rfl


/-- Local rank comparisons suffice. For a four-dimensional list of directions,
choose C maximizing E outside <B>, and D maximizing G outside <B,C>. -/
theorem triple_cap (hb : Determines X B) (hc : Determines X C) (hd : Determines X D)
    (T : StringVar Ω ι) (a : K)
    (ab : p.H L (X ⊞ B) ≤ a) (ac : p.H L (X ⊞ C) ≤ a) (ad : p.H L (X ⊞ D) ≤ a)
    (abc : p.H L (X ⊞ B ⊞ C) ≤ a) (adc : p.H L (X ⊞ D ⊞ C) ≤ a)
    (adb : p.H L (X ⊞ (D ⊞ B)) ≤ a) (adbc : p.H L (X ⊞ (D ⊞ B) ⊞ C) ≤ a)
    (e1 : E (p.H L) X B D ≤ E (p.H L) X B C)
    (e2 : E (p.H L) X B (C ⊞ D) ≤ E (p.H L) X B C)
    (g1 : p.H L (obs X B C T) ≤ p.H L (obs X B C D))
    (g2 : p.H L (obs X B C (D ⊞ T)) ≤ p.H L (obs X B C D)) :
    fiftyOne (p.H L X) ≤ oneThirtyOne a := by
  have s := p.shannon L
  have acb : p.H L (X ⊞ C ⊞ B) ≤ a := by rw [swap_tail]; exact abc
  have h := le_trans (anchor_bound s X B) (add_le_add (le_refl _) ab)
  have he := le_trans (direction_bound s X B C) (add_le_add ac acb)
  have hh := le_trans (cross4 s X B C D) (add_le_add e1 e2)
  have hh' := le_trans (p.cross5 L X B C D T) (add_le_add g1 g2)
  have two : three (p.H L X) + E (p.H L) X B C ≤ twice (p.H L (pair B C)) + five a := by
    apply le_trans (p.copy_ineq L hb hc)
    apply add_le_add (le_refl _)
    apply rearrange (add_le_add ab (add2 (add_le_add ac acb)))
    · rfl
    · simp only [twice,five,three]; ac_rfl
  apply triple_numbers h he hh hh' two
  apply le_trans (p.triple_copy L hb hc hd)
  apply rearrange (add_le_add (add_le_add (add_le_add (le_refl _) (add3 ac))
    (add_le_add ab abc)) (add2 (add_le_add (add_le_add ad adc) (add_le_add adb adbc))))
  · rfl
  · simp only [thirteen,three,five,twice]
    ac_rfl

#print axioms triple_cap
end Law
end
end Flats
