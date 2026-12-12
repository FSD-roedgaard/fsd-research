import Shannon

namespace Flats.Law
open CubeEntropy
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω α β δ : Type}
variable (p : Law Ω K) (D : Ω → δ)

/-- Outcome space of the conditional coupling. -/
def Twins := {z : Ω × Ω // D z.1 = D z.2}
variable {D}
def fst (z : Twins D) := z.val.1
def snd (z : Twins D) := z.val.2
theorem agree (z : Twins D) : D (fst z) = D (snd z) := z.property
variable (D)

def atom (F : Twins D → K) (x y : Ω) : K :=
  if h : D x = D y then F ⟨(x,y),h⟩ * (p.mass D x)⁻¹ else 0
def couple (F : Twins D → K) := p.ev (fun x => p.ev (p.atom D F x))

theorem marginal1 (f : Ω → K) : p.couple D (fun z => f (fst z)) = p.ev f := by
  unfold couple
  apply congrArg p.ev
  funext x
  have h : p.atom D (fun z => f (fst z)) x =
       (fun y => hit D x y * (f x * (p.mass D x)⁻¹)) := by
    funext y
    by_cases e : D x = D y
    · simp [atom,hit,e,fst]
    · simp [atom,hit,e,Ne.symm e]
  rw [h,p.lin.times]
  change p.mass D _ * _ = _
  rw [mul_left_comm,mul_inv_cancel₀ (p.mpos D x).ne',mul_one]

theorem marginal2 (f : Ω → K) : p.couple D (fun z => f (snd z)) = p.ev f := by
  unfold couple
  rw [p.swap p.ev p.lin]
  apply congrArg p.ev
  funext y
  have h : (fun x => p.atom D (fun z => f (snd z)) x y) =
       (fun x => hit D y x * (f y * (p.mass D y)⁻¹)) := by
    funext x
    by_cases e : D x = D y
    · simp [atom,hit,e,snd,p.mcongr D e]
    · simp [atom,hit,e]
  rw [h,p.lin.times]
  change p.mass D _ * _ = _
  rw [mul_left_comm,mul_inv_cancel₀ (p.mpos D y).ne',mul_one]

def twinLaw : Law (Twins D) K where
  ev := p.couple D
  lin := by
    constructor
    · intro F G
      unfold couple
      rw [← p.lin.plus]
      apply congrArg p.ev
      funext x
      rw [← p.lin.plus]
      apply congrArg p.ev
      funext y
      simp only [atom]
      split <;> simp [add_mul]
    · intro F a
      unfold couple
      rw [← p.lin.times]
      apply congrArg p.ev
      funext x
      rw [← p.lin.times]
      apply congrArg p.ev
      funext y
      simp only [atom]
      split
      · ac_rfl
      · simp
    · unfold couple
      have h x : p.atom D (fun _ => 0) x = (fun _ => 0) := by funext y; simp [atom]
      simp only [h,p.lin.zero]
  one := (p.marginal1 D (fun _ => 1)).trans p.one
  mono := by
    intro F G h
    apply p.mono
    intro x
    apply p.mono
    intro y
    simp only [atom]
    split
    · exact mul_le_mul_of_nonneg_right (h _) (inv_pos.mpr (p.mpos _ _)).le
    · exact le_refl _
  pos := by
    intro F z h hp
    have hn x y : 0 ≤ p.atom D F x y := by
      unfold atom
      split
      · exact mul_nonneg (h _) (inv_pos.mpr (p.mpos _ _)).le
      · exact le_refl _
    apply p.pos (fst z) (fun x => p.nonneg (hn x))
    apply p.pos (snd z) (hn _)
    unfold atom
    rw [dif_pos (agree z)]
    exact mul_pos hp (inv_pos.mpr (p.mpos _ _))
  swap := by
    intro I n ln F
    unfold couple
    rw [← p.swap n ln (fun x i => p.ev (p.atom D (fun z => F z i) x))]
    apply congrArg p.ev
    funext x
    rw [← p.swap n ln (fun y i => p.atom D (fun z => F z i) x y)]
    apply congrArg p.ev
    funext y
    by_cases e : D x = D y
    · simp only [atom,dif_pos e,ln.times]
    · simp only [atom,dif_neg e,ln.zero]


theorem mass1 (A : Ω → α) (z : Twins D) :
    (p.twinLaw D).mass (A ∘ fst) z = p.mass A (fst z) :=
  p.marginal1 D (hit A (fst z))

theorem mass2 (A : Ω → α) (z : Twins D) :
    (p.twinLaw D).mass (A ∘ snd) z = p.mass A (snd z) :=
  p.marginal2 D (hit A (snd z))

theorem H1 (L : Log K) (A : Ω → α) :
    (p.twinLaw D).H L (A ∘ fst) = p.H L A := by
  unfold H
  simp_rw [p.mass1]
  exact p.marginal1 D (fun x => -L.val (p.mass A x))

theorem H2 (L : Log K) (A : Ω → α) :
    (p.twinLaw D).H L (A ∘ snd) = p.H L A := by
  unfold H
  simp_rw [p.mass2]
  exact p.marginal2 D (fun x => -L.val (p.mass A x))

variable {D}
theorem product_mass {A : Ω → α} {B : Ω → β} (ha : Determines A D) (hb : Determines B D)
    (z : Twins D) :
    (p.twinLaw D).mass (pair (A ∘ fst) (B ∘ snd)) z =
    p.mass A (fst z) * p.mass B (snd z) * (p.mass D (fst z))⁻¹ := by
  have he : p.atom D (hit (pair (A ∘ fst) (B ∘ snd)) z) =
      fun x y => hit B (snd z) y * (p.mass D (fst z))⁻¹ * hit A (fst z) x := by
    funext x y
    by_cases e : A x = A (fst z)
    · by_cases f : B y = B (snd z)
      · have hd : D x = D y := (ha _ _ e).trans ((agree z).trans (hb _ _ f).symm)
        have h1 := p.mcongr D (ha _ _ e)
        simp [atom,hd,h1,hit,pair,fst,snd] at *
        simp [e,f]
      · simp only [atom,hit]
        split <;> simp [pair,fst,snd] at *; simp [f]
    · simp only [atom,hit]
      split <;> simp [pair,fst,snd] at *; simp [e]
  change p.couple D _ = _
  unfold couple
  rw [he]
  simp only [p.lin.times]
  simp only [mul_comm _ (hit A (fst z) _), p.lin.times]
  unfold mass
  ac_rfl

theorem joint_entropy (L : Log K) {A : Ω → α} {B : Ω → β}
    (ha : Determines A D) (hb : Determines B D) :
    (p.twinLaw D).H L (pair (A ∘ fst) (B ∘ snd)) + p.H L D = p.H L A + p.H L B := by
  let t := p.twinLaw D
  have hd z :
      -L.val (t.mass (pair (A ∘ fst) (B ∘ snd)) z) + -L.val (t.mass (D ∘ fst) z)
        = -L.val (t.mass (A ∘ fst) z) + -L.val (t.mass (B ∘ snd) z) := by
    dsimp only [t]
    rw [p.mass1,p.mass1,p.mass2,p.product_mass ha hb]
    have a := p.mpos A (fst z)
    have b := p.mpos B (snd z)
    have d := p.mpos D (fst z)
    rw [L.mul (mul_pos a b) (inv_pos.mpr d), L.inv d,L.mul a b]
    simp only [neg_add,neg_neg]
    rw [add_assoc,add_neg_cancel,add_zero]
  have hh : t.H L (pair (A ∘ fst) (B ∘ snd)) + t.H L (D ∘ fst) =
       t.H L (A ∘ fst) + t.H L (B ∘ snd) := by
    unfold H
    rw [← t.lin.plus, ← t.lin.plus]
    exact congrArg t.ev (funext hd)
  dsimp only [t] at hh
  rwa [p.H1,p.H1,p.H2] at hh

#print axioms twinLaw
#print axioms joint_entropy
end
end Flats.Law
