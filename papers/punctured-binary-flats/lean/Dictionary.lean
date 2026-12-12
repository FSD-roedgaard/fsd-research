import Four

namespace Flats
open CubeEntropy
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω ι α : Type}
local infixl:65 " ⊞ " => plus

theorem nat_le_0 (n : ℕ) : (0:K) ≤ (n:K) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact add_nonneg ih zero_le_one

theorem nat_increase {a b : ℕ} (ha : a < b) : (a:K) < (b:K) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_lt ha
  rw [Nat.cast_succ,Nat.cast_add,add_assoc]
  exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (nat_le_0 c) one_pos)

theorem nat_positive {a : ℕ} (ha : 0 < a) : 0 < (a:K) := by
  simpa only [Nat.cast_zero] using nat_increase (K:=K) ha

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cast_mul (a b : ℕ) : ((a*b:ℕ):K) = a*(b:K) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,Nat.cast_add,Nat.cast_succ,ih,mul_add,mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cast_pow (a b : ℕ) : ((a^b:ℕ):K) = (a:K)^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.pow_succ,pow_succ,cast_mul,ih]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weigh_const (xs : List α) (w : K) :
    weigh (fun _ => w) xs (fun _ => 1) = xs.length * w := by
  induction xs with
  | nil => simp [weigh]
  | cons z xs ih => simp [weigh,ih,add_mul,add_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weigh_absent (xs : List α) (w : K) (z : α) (hz : z ∉ xs) :
    weigh (fun _ => w) xs (fun x => if x = z then 1 else 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at hz
    simp [weigh,Ne.symm hz.1, ih hz.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weigh_unique (xs : List α) (w : K) (z : α) (hd : xs.Nodup) (hz : z ∈ xs) :
    weigh (fun _ => w) xs (fun x => if x = z then 1 else 0) = w := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hz with e|e
    · subst x
      simp [weigh,weigh_absent xs w z h1]
    · have hn : x ≠ z := by intro eq; subst z; exact h1 e
      simp [weigh,hn,ih h2 e]

namespace Law
variable (p : Law Ω K) (L : Log K)

theorem reciprocal (A : Ω → α) (ys : List α) (hd : ys.Nodup) (hy : ∀ x, A x ∈ ys) :
    p.ev (fun x => (p.mass A x)⁻¹) ≤ (ys.length:K) := by
  let T x y := (if y = A x then 1 else 0) * (p.mass A x)⁻¹
  let q := weigh (fun _ => (1:K)) ys
  have ql : Lin q := weigh_lin _ _
  have h x : q (T x) = (p.mass A x)⁻¹ := by
    simp only [T, ql.times]
    unfold q
    rw [weigh_unique _ _ _ hd (hy x), one_mul]
  have hh : p.ev (fun x => (p.mass A x)⁻¹) = q (fun y => p.ev (fun x => T x y)) := by
    rw [← p.swap q ql T]
    exact congrArg p.ev (funext fun x => (h x).symm)
  have hu : (ys.length:K) = q (fun _ => 1) := by unfold q; rw [weigh_const,mul_one]
  rw [hh,hu]
  apply weigh_mono _ _ (fun _ => one_pos)
  intro y
  by_cases hy : ∃ u, A u = y
  · obtain ⟨u,rfl⟩ := hy
    have ht : (fun x => T x (A u)) = (fun x => hit A u x * (p.mass A u)⁻¹) := by
      funext x
      by_cases e : A x = A u
      · simp [T,hit,e,p.mcongr A e]
      · simp [T,hit,e, Ne.symm e]
    rw [ht,p.lin.times]
    exact le_of_eq (mul_inv_cancel₀ (p.mpos A u).ne')
  · have h' x : y ≠ A x := fun e => hy ⟨x,e.symm⟩
    simp [T,h',p.lin.zero]

theorem entropy_max (A : Ω → α) (ys : List α) (hd : ys.Nodup)
    (hy : ∀ x, A x ∈ ys) (hn : 0 < ys.length) :
    p.H L A ≤ L.val (ys.length:K) := by
  have ny := nat_positive (K:=K) hn
  apply sub_nonpos.mp
  unfold H
  rw [← p.const (L.val (ys.length:K)), ← p.diff]
  apply le_trans (b:=p.ev (fun x => (p.mass A x)⁻¹ * (ys.length:K)⁻¹ - 1))
  · apply p.mono
    intro x
    have m := p.mpos A x
    have h := L.tangent (mul_pos (inv_pos.mpr m) (inv_pos.mpr ny))
    rwa [L.mul (inv_pos.mpr m) (inv_pos.mpr ny),L.inv m,L.inv ny,← sub_eq_add_neg] at h
  · rw [p.diff,p.lin.times,p.one]
    apply sub_nonpos.mpr
    have h := mul_le_mul_of_nonneg_right (p.reciprocal A ys hd hy) (inv_pos.mpr ny).le
    rwa [mul_inv_cancel₀ ny.ne'] at h
end Law


#print axioms Flats.Law.entropy_max
