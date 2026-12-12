import Law

namespace Flats
open CubeEntropy
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω α β δ : Type}

/-- Natural logarithm restricted to positive arguments. No entropy axioms. -/
structure Log (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  val : K → K
  mul : ∀ {x y}, 0 < x → 0 < y → val (x*y) = val x + val y
  tangent : ∀ {x}, 0 < x → val x ≤ x - 1

namespace Log
variable (L : Log K)
theorem unit : L.val 1 = 0 := by
  have h := L.mul one_pos one_pos
  rw [one_mul] at h
  exact add_left_cancel ((add_zero _).trans h) |>.symm

theorem inv {x : K} (h : 0 < x) : L.val x⁻¹ = -L.val x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← L.mul (inv_pos.mpr h) h, inv_mul_cancel₀ h.ne', L.unit]

theorem strict {x y : K} (hx : 0 < x) (h : x < y) : L.val x < L.val y := by
  have hy := lt_trans hx h
  have hs := mul_lt_mul_of_pos_right h (inv_pos.mpr hy)
  rw [mul_inv_cancel₀ hy.ne'] at hs
  have ht := lt_of_le_of_lt (L.tangent (mul_pos hx (inv_pos.mpr hy))) (sub_neg.mpr hs)
  rw [L.mul hx (inv_pos.mpr hy),L.inv hy,← sub_eq_add_neg] at ht
  exact sub_neg.mp ht

theorem mono {x y : K} (hx : 0 < x) (h : x ≤ y) : L.val x ≤ L.val y := by
  rcases lt_or_eq_of_le h with hlt|eq
  · exact (L.strict hx hlt).le
  · exact le_of_eq (congrArg L.val eq)
end Log

namespace Law
variable (p : Law Ω K) (L : Log K)
def H {α : Type} (A : Ω → α) := p.ev (fun x => -L.val (p.mass A x))

/-- For (A(v), B(w)) the corresponding joint cell is empty or one whole fibre.
    Reweight by the inverse mass of that fibre and use the common image D. -/
theorem fibre {A : Ω → α} {B : Ω → β} {D : Ω → δ}
    (ha : Determines A D) (hb : Determines B D) (v w : Ω) :
    p.ev (fun u => hit A u v * hit B u w * (p.mass (pair A B) u * p.mass D u)⁻¹)
      ≤ hit D v w * (p.mass D v)⁻¹ := by
  by_cases h : ∃ z, A v = A z ∧ B w = B z
  · obtain ⟨z,h1,h2⟩ := h
    have hd := ha _ _ h1
    have hw := hb _ _ h2
    have aux : (fun u => hit A u v * hit B u w * (p.mass (pair A B) u * p.mass D u)⁻¹)
        = (fun u => hit (pair A B) z u * (p.mass (pair A B) z * p.mass D v)⁻¹) := by
      funext u
      by_cases h3 : A v = A u
      · by_cases h4 : B w = B u
        · have hj : pair A B u = pair A B z := Prod.ext (h3.symm.trans h1) (h4.symm.trans h2)
          rw [p.mcongr _ hj,p.mcongr D (ha _ _ h3.symm)]
          simp [hit,h3,h4,hj]
        · have hj : pair A B u ≠ pair A B z := fun e => h4 (h2.trans (Prod.mk.inj e).2.symm)
          simp [hit,h4,hj]
      · have hj : pair A B u ≠ pair A B z := fun e => h3 (h1.trans (Prod.mk.inj e).1.symm)
        simp [hit,h3,hj]
    rw [aux,p.lin.times]
    change p.mass (pair A B) z * _ ≤ _
    rw [mul_inv_rev, mul_comm (p.mass D v)⁻¹, ← mul_assoc, mul_inv_cancel₀ (p.mpos _ _).ne']
    simp [hit,hw.trans hd.symm]
  · have aux : (fun u => hit A u v * hit B u w * (p.mass (pair A B) u * p.mass D u)⁻¹)
        = (fun _ => (0:K)) := by
      funext u
      by_cases e : A v = A u
      · have e' : B w ≠ B u := fun h' => h ⟨u,e,h'⟩
        simp [hit,e']
      · simp [hit,e]
    rw [aux,p.lin.zero]
    simp only [hit]
    split
    · rw [one_mul]
      exact (inv_pos.mpr (p.mpos D v)).le
    · simp

theorem mass_ratio {A : Ω → α} {B : Ω → β} {D : Ω → δ}
    (ha : Determines A D) (hb : Determines B D) :
    p.ev (fun u => p.mass A u * p.mass B u * (p.mass (pair A B) u * p.mass D u)⁻¹) ≤ 1 := by
  let T u := (p.mass (pair A B) u * p.mass D u)⁻¹
  let R u v w := hit A u v * hit B u w * T u
  have h u : p.mass A u * p.mass B u * T u = p.ev (fun v => p.ev (R u v)) := by
    simp only [R]
    have hh v : p.ev (fun w => hit A u v * hit B u w * T u) = hit A u v * (p.mass B u * T u) := by
      rw [p.lin.times]
      simp only [mul_comm (hit A u v) _, p.lin.times]
      unfold mass
      ac_rfl
    simp_rw [hh]
    rw [p.lin.times, ← mul_assoc]
    rfl
  change p.ev (fun u => p.mass A u * p.mass B u * T u) ≤ 1
  simp_rw [h]
  rw [p.swap p.ev p.lin (fun u v => p.ev (R u v)),← p.one]
  apply p.mono
  intro v
  rw [p.swap p.ev p.lin (fun u w => R u v w)]
  calc
    _ ≤ p.ev (fun w => hit D v w * (p.mass D v)⁻¹) := p.mono (p.fibre ha hb v)
    _ = 1 := by rw [p.lin.times]; exact mul_inv_cancel₀ (p.mpos D v).ne'


theorem submodular {A : Ω → α} {B : Ω → β} {D : Ω → δ}
    (ha : Determines A D) (hb : Determines B D) :
    p.H L (pair A B) + p.H L D ≤ p.H L A + p.H L B := by
  apply sub_nonpos.mp
  unfold H
  rw [← p.lin.plus, ← p.lin.plus, ← p.diff]
  let T x := p.mass A x * p.mass B x * (p.mass (pair A B) x * p.mass D x)⁻¹
  apply le_trans (b := p.ev (fun x => T x - 1))
  · apply p.mono
    intro x
    have hj := p.mpos (pair A B) x
    have hd := p.mpos D x
    have hf := mul_pos hj hd
    have h1 := p.mpos A x
    have h2 := p.mpos B x
    have h := L.tangent (mul_pos (mul_pos h1 h2) (inv_pos.mpr hf))
    rw [L.mul (mul_pos h1 h2) (inv_pos.mpr hf), L.inv hf,L.mul hj hd,L.mul h1 h2] at h
    apply le_trans (le_of_eq _) h
    simp only [sub_eq_add_neg,neg_add,neg_neg]
    ac_rfl
  · rw [p.diff,p.one]
    exact sub_nonpos.mpr (p.mass_ratio ha hb)

theorem shannon : Shannon (p.H L) where
  monotone := by
    intro α β A B h
    exact p.mono (fun x => neg_le_neg (L.mono (p.mpos A x) (p.mle h x)))
  subadd := by
    intro α β A B
    let D := fun (_:Ω) => ()
    have h := p.submodular L (A:=A) (B:=B) (D:=D)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    have hc : p.H L D = 0 := by
      have hm x : p.mass D x = 1 := by
        unfold mass
        rw [show hit D x = (fun _ => (1:K)) by funext y; simp [hit,D], p.one]
      unfold H
      simp_rw [hm, L.unit,neg_zero]
      exact p.lin.zero
    rwa [hc,add_zero] at h
  shared := fun _ _ _ ha hb => p.submodular L ha hb

#print axioms shannon
end Law
end
end Flats
