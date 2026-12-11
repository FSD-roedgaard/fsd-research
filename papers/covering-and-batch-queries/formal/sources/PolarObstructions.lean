import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
namespace C03Polar
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev F := ZMod 2
abbrev V := Fin 11 → F
abbrev M := Fin 11 → Fin 11 → F
def alt (u v : V) (i j : Fin 11) := u i*v j+u j*v i
def diag (mask : Nat) (i j : Fin 11) : F :=
  if j.val=i.val+5 ∧ i.val<5 ∧ mask.testBit i.val then 1 else 0

def pf4 (T : M) (i j k l : Fin 11) :=
  T i j*T k l + T i k*T j l + T i l*T j k
def pf6 (T : M) (a b c d e f : Fin 11) :=
  T a b * pf4 T c d e f + T a c * pf4 T b d e f + T a d * pf4 T b c e f +
  T a e * pf4 T b c d f + T a f * pf4 T b c d e

theorem alt4 (u v : V) (i j k l : Fin 11) : pf4 (alt u v) i j k l=0 := by
  simp only [pf4,alt]
  unfold F at *
  ring_nf
  simp only [show (2 : ZMod 2)=0 by decide,mul_zero,add_zero,zero_add]

theorem split (P Q : M) (a b c d e f : Fin 11) :
  pf6 (fun i j => P i j+Q i j) a b c d e f =
    pf6 P a b c d e f + pf6 Q a b c d e f
    + P a b * pf4 Q c d e f
    + P a c * pf4 Q b d e f
    + P a d * pf4 Q b c e f
    + P a e * pf4 Q b c d f
    + P a f * pf4 Q b c d e
    + P b c * pf4 Q a d e f
    + P b d * pf4 Q a c e f
    + P b e * pf4 Q a c d f
    + P b f * pf4 Q a c d e
    + P c d * pf4 Q a b e f
    + P c e * pf4 Q a b d f
    + P c f * pf4 Q a b d e
    + P d e * pf4 Q a b c f
    + P d f * pf4 Q a b c e
    + P e f * pf4 Q a b c d
    + Q a b * pf4 P c d e f
    + Q a c * pf4 P b d e f
    + Q a d * pf4 P b c e f
    + Q a e * pf4 P b c d f
    + Q a f * pf4 P b c d e
    + Q b c * pf4 P a d e f
    + Q b d * pf4 P a c e f
    + Q b e * pf4 P a c d f
    + Q b f * pf4 P a c d e
    + Q c d * pf4 P a b e f
    + Q c e * pf4 P a b d f
    + Q c f * pf4 P a b d e
    + Q d e * pf4 P a b c f
    + Q d f * pf4 P a b c e
    + Q e f * pf4 P a b c d
 := by unfold pf6 pf4; ring

theorem two6 (u v w z : V) (a b c d e f : Fin 11) :
    pf6 (fun i j => alt u v i j+alt w z i j) a b c d e f=0 := by
  rw [split]
  simp only [pf6,alt4,mul_zero,add_zero]

theorem move (a b c : F) (h : a+b=c) : b=a+c := by
  exact (by decide : ∀ x y z : ZMod 2, x+y=z → y=x+z) a b c h
theorem binary (t : F) : t=0 ∨ t=1 := (by decide : ∀ s : ZMod 2, s=0 ∨ s=1) t

/-- Finitely many polar product coefficients forced by difference of two raw gates. -/
def Relation (delta mask : Nat) (s : F) (a b c d : V) : Prop :=
  ∀ i j : Fin 11, i<j → j.val<10 →
    alt a b i j + alt c d i j = diag delta i j + s*diag mask i j

def Outside (a b c d : V) : Prop :=
  ∀ i j : Fin 11, i<j → j.val<10 → (2 ≤ i.val % 5) → (2 ≤ j.val % 5) →
    alt a b i j + alt c d i j = diag 29 i j

theorem bad2 (a b c d : V) (h : Outside a b c d) : False := by
  have H := two6 a b c d 2 3 4 7 8 9
  have h2_3 := h 2 3 (by decide) (by decide) (by decide) (by decide)
  have h2_4 := h 2 4 (by decide) (by decide) (by decide) (by decide)
  have h2_7 := h 2 7 (by decide) (by decide) (by decide) (by decide)
  have h2_8 := h 2 8 (by decide) (by decide) (by decide) (by decide)
  have h2_9 := h 2 9 (by decide) (by decide) (by decide) (by decide)
  have h3_4 := h 3 4 (by decide) (by decide) (by decide) (by decide)
  have h3_7 := h 3 7 (by decide) (by decide) (by decide) (by decide)
  have h3_8 := h 3 8 (by decide) (by decide) (by decide) (by decide)
  have h3_9 := h 3 9 (by decide) (by decide) (by decide) (by decide)
  have h4_7 := h 4 7 (by decide) (by decide) (by decide) (by decide)
  have h4_8 := h 4 8 (by decide) (by decide) (by decide) (by decide)
  have h4_9 := h 4 9 (by decide) (by decide) (by decide) (by decide)
  have h7_8 := h 7 8 (by decide) (by decide) (by decide) (by decide)
  have h7_9 := h 7 9 (by decide) (by decide) (by decide) (by decide)
  have h8_9 := h 8 9 (by decide) (by decide) (by decide) (by decide)
  simp only [pf6,pf4,h2_3,h2_4,h2_7,h2_8,h2_9,h3_4,h3_7,h3_8,h3_9,h4_7,h4_8,h4_9,h7_8,h7_9,h8_9] at H
  exact (by decide : ¬ _) H

theorem bad3_0 (a b c d : V) (h : Relation 27 7 0 a b c d) : False := by
  have H := two6 a b c d 0 1 3 5 6 8
  have h0_1 := h 0 1 (by decide) (by decide)
  have h0_3 := h 0 3 (by decide) (by decide)
  have h0_5 := h 0 5 (by decide) (by decide)
  have h0_6 := h 0 6 (by decide) (by decide)
  have h0_8 := h 0 8 (by decide) (by decide)
  have h1_3 := h 1 3 (by decide) (by decide)
  have h1_5 := h 1 5 (by decide) (by decide)
  have h1_6 := h 1 6 (by decide) (by decide)
  have h1_8 := h 1 8 (by decide) (by decide)
  have h3_5 := h 3 5 (by decide) (by decide)
  have h3_6 := h 3 6 (by decide) (by decide)
  have h3_8 := h 3 8 (by decide) (by decide)
  have h5_6 := h 5 6 (by decide) (by decide)
  have h5_8 := h 5 8 (by decide) (by decide)
  have h6_8 := h 6 8 (by decide) (by decide)
  simp only [pf6,pf4,h0_1,h0_3,h0_5,h0_6,h0_8,h1_3,h1_5,h1_6,h1_8,h3_5,h3_6,h3_8,h5_6,h5_8,h6_8] at H
  exact (by decide : ¬ _) H

theorem bad3_1 (a b c d : V) (h : Relation 27 7 1 a b c d) : False := by
  have H := two6 a b c d 2 3 4 7 8 9
  have h2_3 := h 2 3 (by decide) (by decide)
  have h2_4 := h 2 4 (by decide) (by decide)
  have h2_7 := h 2 7 (by decide) (by decide)
  have h2_8 := h 2 8 (by decide) (by decide)
  have h2_9 := h 2 9 (by decide) (by decide)
  have h3_4 := h 3 4 (by decide) (by decide)
  have h3_7 := h 3 7 (by decide) (by decide)
  have h3_8 := h 3 8 (by decide) (by decide)
  have h3_9 := h 3 9 (by decide) (by decide)
  have h4_7 := h 4 7 (by decide) (by decide)
  have h4_8 := h 4 8 (by decide) (by decide)
  have h4_9 := h 4 9 (by decide) (by decide)
  have h7_8 := h 7 8 (by decide) (by decide)
  have h7_9 := h 7 9 (by decide) (by decide)
  have h8_9 := h 8 9 (by decide) (by decide)
  simp only [pf6,pf4,h2_3,h2_4,h2_7,h2_8,h2_9,h3_4,h3_7,h3_8,h3_9,h4_7,h4_8,h4_9,h7_8,h7_9,h8_9] at H
  exact (by decide : ¬ _) H

theorem bad3 (a b c d : V) (s : F) (h : Relation 27 7 s a b c d) : False := by
  rcases binary s with rfl | rfl
  · exact bad3_0 a b c d h
  · exact bad3_1 a b c d h

theorem bad4_0 (a b c d : V) (h : Relation 22 15 0 a b c d) : False := by
  have H := two6 a b c d 1 2 4 6 7 9
  have h1_2 := h 1 2 (by decide) (by decide)
  have h1_4 := h 1 4 (by decide) (by decide)
  have h1_6 := h 1 6 (by decide) (by decide)
  have h1_7 := h 1 7 (by decide) (by decide)
  have h1_9 := h 1 9 (by decide) (by decide)
  have h2_4 := h 2 4 (by decide) (by decide)
  have h2_6 := h 2 6 (by decide) (by decide)
  have h2_7 := h 2 7 (by decide) (by decide)
  have h2_9 := h 2 9 (by decide) (by decide)
  have h4_6 := h 4 6 (by decide) (by decide)
  have h4_7 := h 4 7 (by decide) (by decide)
  have h4_9 := h 4 9 (by decide) (by decide)
  have h6_7 := h 6 7 (by decide) (by decide)
  have h6_9 := h 6 9 (by decide) (by decide)
  have h7_9 := h 7 9 (by decide) (by decide)
  simp only [pf6,pf4,h1_2,h1_4,h1_6,h1_7,h1_9,h2_4,h2_6,h2_7,h2_9,h4_6,h4_7,h4_9,h6_7,h6_9,h7_9] at H
  exact (by decide : ¬ _) H

theorem bad4_1 (a b c d : V) (h : Relation 22 15 1 a b c d) : False := by
  have H := two6 a b c d 0 3 4 5 8 9
  have h0_3 := h 0 3 (by decide) (by decide)
  have h0_4 := h 0 4 (by decide) (by decide)
  have h0_5 := h 0 5 (by decide) (by decide)
  have h0_8 := h 0 8 (by decide) (by decide)
  have h0_9 := h 0 9 (by decide) (by decide)
  have h3_4 := h 3 4 (by decide) (by decide)
  have h3_5 := h 3 5 (by decide) (by decide)
  have h3_8 := h 3 8 (by decide) (by decide)
  have h3_9 := h 3 9 (by decide) (by decide)
  have h4_5 := h 4 5 (by decide) (by decide)
  have h4_8 := h 4 8 (by decide) (by decide)
  have h4_9 := h 4 9 (by decide) (by decide)
  have h5_8 := h 5 8 (by decide) (by decide)
  have h5_9 := h 5 9 (by decide) (by decide)
  have h8_9 := h 8 9 (by decide) (by decide)
  simp only [pf6,pf4,h0_3,h0_4,h0_5,h0_8,h0_9,h3_4,h3_5,h3_8,h3_9,h4_5,h4_8,h4_9,h5_8,h5_9,h8_9] at H
  exact (by decide : ¬ _) H

theorem bad4 (a b c d : V) (s : F) (h : Relation 22 15 s a b c d) : False := by
  rcases binary s with rfl | rfl
  · exact bad4_0 a b c d h
  · exact bad4_1 a b c d h

theorem five_first_nonzero (a b c d : V) (h : Relation 6 31 1 a b c d) : False := by
  have H := two6 a b c d 0 3 4 5 8 9
  have h0_3 := h 0 3 (by decide) (by decide)
  have h0_4 := h 0 4 (by decide) (by decide)
  have h0_5 := h 0 5 (by decide) (by decide)
  have h0_8 := h 0 8 (by decide) (by decide)
  have h0_9 := h 0 9 (by decide) (by decide)
  have h3_4 := h 3 4 (by decide) (by decide)
  have h3_5 := h 3 5 (by decide) (by decide)
  have h3_8 := h 3 8 (by decide) (by decide)
  have h3_9 := h 3 9 (by decide) (by decide)
  have h4_5 := h 4 5 (by decide) (by decide)
  have h4_8 := h 4 8 (by decide) (by decide)
  have h4_9 := h 4 9 (by decide) (by decide)
  have h5_8 := h 5 8 (by decide) (by decide)
  have h5_9 := h 5 9 (by decide) (by decide)
  have h8_9 := h 8 9 (by decide) (by decide)
  simp only [pf6,pf4,h0_3,h0_4,h0_5,h0_8,h0_9,h3_4,h3_5,h3_8,h3_9,h4_5,h4_8,h4_9,h5_8,h5_9,h8_9] at H
  exact (by decide : ¬ _) H

theorem five_second_nonzero (a b c d : V) (h : Relation 9 31 1 a b c d) : False := by
  have H := two6 a b c d 1 2 4 6 7 9
  have h1_2 := h 1 2 (by decide) (by decide)
  have h1_4 := h 1 4 (by decide) (by decide)
  have h1_6 := h 1 6 (by decide) (by decide)
  have h1_7 := h 1 7 (by decide) (by decide)
  have h1_9 := h 1 9 (by decide) (by decide)
  have h2_4 := h 2 4 (by decide) (by decide)
  have h2_6 := h 2 6 (by decide) (by decide)
  have h2_7 := h 2 7 (by decide) (by decide)
  have h2_9 := h 2 9 (by decide) (by decide)
  have h4_6 := h 4 6 (by decide) (by decide)
  have h4_7 := h 4 7 (by decide) (by decide)
  have h4_9 := h 4 9 (by decide) (by decide)
  have h6_7 := h 6 7 (by decide) (by decide)
  have h6_9 := h 6 9 (by decide) (by decide)
  have h7_9 := h 7 9 (by decide) (by decide)
  simp only [pf6,pf4,h1_2,h1_4,h1_6,h1_7,h1_9,h2_4,h2_6,h2_7,h2_9,h4_6,h4_7,h4_9,h6_7,h6_9,h7_9] at H
  exact (by decide : ¬ _) H

theorem first (a b c d : V) (h : Relation 6 31 0 a b c d) : alt a b 2 7 + alt a b 1 6 + 1 = 0 := by
  have e1_2 : alt c d 1 2 = alt a b 1 2+0 := move _ _ _ (h 1 2 (by decide) (by decide))
  have e1_6 : alt c d 1 6 = alt a b 1 6+1 := move _ _ _ (h 1 6 (by decide) (by decide))
  have e1_7 : alt c d 1 7 = alt a b 1 7+0 := move _ _ _ (h 1 7 (by decide) (by decide))
  have e2_6 : alt c d 2 6 = alt a b 2 6+0 := move _ _ _ (h 2 6 (by decide) (by decide))
  have e2_7 : alt c d 2 7 = alt a b 2 7+1 := move _ _ _ (h 2 7 (by decide) (by decide))
  have e6_7 : alt c d 6 7 = alt a b 6 7+0 := move _ _ _ (h 6 7 (by decide) (by decide))
  calc
    _ = pf4 (alt c d) 1 2 6 7 - pf4 (alt a b) 1 2 6 7 := by
      simp only [pf4,e1_2,e1_6,e1_7,e2_6,e2_7,e6_7]
      ring
    _ = 0 := by rw [alt4,alt4,sub_self]

theorem second1 (a b c d : V) (h : Relation 9 31 0 a b c d) : alt a b 1 6 = 0 := by
  have e0_1 : alt c d 0 1 = alt a b 0 1+0 := move _ _ _ (h 0 1 (by decide) (by decide))
  have e0_5 : alt c d 0 5 = alt a b 0 5+1 := move _ _ _ (h 0 5 (by decide) (by decide))
  have e0_6 : alt c d 0 6 = alt a b 0 6+0 := move _ _ _ (h 0 6 (by decide) (by decide))
  have e1_5 : alt c d 1 5 = alt a b 1 5+0 := move _ _ _ (h 1 5 (by decide) (by decide))
  have e1_6 : alt c d 1 6 = alt a b 1 6+0 := move _ _ _ (h 1 6 (by decide) (by decide))
  have e5_6 : alt c d 5 6 = alt a b 5 6+0 := move _ _ _ (h 5 6 (by decide) (by decide))
  calc
    _ = pf4 (alt c d) 0 1 5 6 - pf4 (alt a b) 0 1 5 6 := by
      simp only [pf4,e0_1,e0_5,e0_6,e1_5,e1_6,e5_6]
      ring
    _ = 0 := by rw [alt4,alt4,sub_self]

theorem second2 (a b c d : V) (h : Relation 9 31 0 a b c d) : alt a b 2 7 = 0 := by
  have e0_2 : alt c d 0 2 = alt a b 0 2+0 := move _ _ _ (h 0 2 (by decide) (by decide))
  have e0_5 : alt c d 0 5 = alt a b 0 5+1 := move _ _ _ (h 0 5 (by decide) (by decide))
  have e0_7 : alt c d 0 7 = alt a b 0 7+0 := move _ _ _ (h 0 7 (by decide) (by decide))
  have e2_5 : alt c d 2 5 = alt a b 2 5+0 := move _ _ _ (h 2 5 (by decide) (by decide))
  have e2_7 : alt c d 2 7 = alt a b 2 7+0 := move _ _ _ (h 2 7 (by decide) (by decide))
  have e5_7 : alt c d 5 7 = alt a b 5 7+0 := move _ _ _ (h 5 7 (by decide) (by decide))
  calc
    _ = pf4 (alt c d) 0 2 5 7 - pf4 (alt a b) 0 2 5 7 := by
      simp only [pf4,e0_2,e0_5,e0_7,e2_5,e2_7,e5_7]
      ring
    _ = 0 := by rw [alt4,alt4,sub_self]

theorem bad5 (a b c d f g : V) (s t : F)
    (h : Relation 6 31 s a b c d) (k : Relation 9 31 t a b f g) : False := by
  rcases binary s with rfl | rfl
  · rcases binary t with rfl | rfl
    · have x := first a b c d h
      rw [second1 a b f g k,second2 a b f g k] at x
      exact (by decide : ¬ _) x
    · exact five_second_nonzero a b f g k
  · exact five_first_nonzero a b c d h

#print axioms bad2
#print axioms bad3
#print axioms bad4
#print axioms bad5
end C03Polar
