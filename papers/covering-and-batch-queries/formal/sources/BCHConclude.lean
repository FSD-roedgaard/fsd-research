import BCHCube
namespace C01BCH
open C01 C01Lift

def cubeFinite : (n : Nat) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := cubeFinite n; inferInstanceAs (Fintype (Bool × Cube n))

theorem cubeCard (n : Nat) : @Fintype.card (Cube n) (cubeFinite n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    letI := cubeFinite n
    change Fintype.card (Bool × Cube n) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    omega

/-- Joining the signed correlation packing lemma to the real binary code. -/
theorem conclude {m k s : Nat} (hs : s ≠ 0) (hm : m < 2^s)
    (C : List (Wire (Cube (pairN m))))
    (cheap : ∀ w, Can (withCache (Aff _) C) k (pairQ m w))
    (cluster : ∀ {M : Nat} (mask : Nat → Cube m)
      (a : Nat → Wire (Cube (pairN m))) (p : Wire (Cube (pairN m))),
      (∀ i, i<M → Aff _ (a i)) →
      (∀ i, i<M → (2:Int)^pairN m ≤ 2^k * |bias (bx (pairQ m (mask i)) (bx (a i) p))|) →
      (∀ i j, i<M → j<M → i≠j → 2*k+1 ≤ active m (addMask m (mask i) (mask j))) →
      M ≤ 2^(2*k+1)-1) :
    m ≤ C.length + k*(s+2) := by
  classical
  obtain ⟨D, mask, size, sep⟩ := cube_packing (k := k) hs hm
  choose a t aff cor using fun i : Fin D => parity_witness C (cheap (mask i.val))
  letI := cubeFinite C.length
  letI : Nonempty (Cube C.length) := ⟨toCube _ (fun _ => false)⟩
  obtain ⟨color,large⟩ := large_fiber t
  let S := Finset.univ.filter (fun i => t i = color)
  have card : D ≤ 2^C.length * S.card := by simpa [cubeCard,S] using large
  let e := S.equivFin.symm
  let ix := fun j : Nat => if hj : j<S.card then (e ⟨j,hj⟩).val.val else 0
  let as := fun j : Nat => if hj : j<S.card then a (e ⟨j,hj⟩).val else zero
  have cl : S.card ≤ 2^(2*k+1)-1 := by
    apply cluster (fun j => mask (ix j)) as (cacheParity C color)
    · intro j hj; simpa [as,hj] using aff (e ⟨j,hj⟩).val
    · intro j hj
      have hc := cor (e ⟨j,hj⟩).val
      have he := (Finset.mem_filter.mp (e ⟨j,hj⟩).property).2
      rw [he] at hc
      simpa [as,ix,hj] using hc
    · intro i j hi hj nij
      simp only [ix,dif_pos hi,dif_pos hj]
      apply sep _ _ (e ⟨i,hi⟩).val.isLt (e ⟨j,hj⟩).val.isLt
      intro h
      exact nij (congrArg Fin.val (e.injective (Subtype.ext (Fin.ext h))))
  have hbig : 2^m < 2^(k*s + C.length + (2*k+1)) := by
    calc
      2^m ≤ 2^(k*s)*D := size
      _ ≤ 2^(k*s)*(2^C.length * S.card) := Nat.mul_le_mul_left _ card
      _ < 2^(k*s)*(2^C.length * 2^(2*k+1)) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        have p : 0 < 2^(2*k+1) := by positivity
        omega
      _ = _ := by rw [pow_add,pow_add]; ring
  have he : m < k*s+C.length+(2*k+1) := by
    by_contra! ho
    have := Nat.pow_le_pow_right (by decide : 0<2) ho
    omega
  rw [Nat.mul_add]
  omega

#print axioms conclude
end C01BCH
