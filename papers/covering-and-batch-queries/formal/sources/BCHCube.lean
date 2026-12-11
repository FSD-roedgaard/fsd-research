import BCH
import Lift
namespace C01BCH
open C01 C01Lift BigOperators

def toCube : (n : Nat) → (Fin n → Bool) → Cube n
  | 0, _ => ()
  | n+1, f => (f 0, toCube n (fun i => f i.succ))

theorem cube_distance (n : Nat) (f g : Fin n → Bool) :
    active n (addMask n (toCube n f) (toCube n g)) =
      ∑ i : Fin n, (if f i ≠ g i then 1 else 0 : Nat) := by
  induction n with
  | zero => simp [toCube,active]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (if f 0 ^^ g 0 then 1 else 0) + _ = _
    rw [ih]
    cases f 0 <;> cases g 0 <;> simp

theorem cube_packing {m k s : Nat} (hs : s ≠ 0) (hm : m < 2^s) :
    ∃ D : Nat, ∃ mask : Nat → Cube m,
      2^m ≤ 2^(k*s)*D ∧ ∀ i j, i<D → j<D → i≠j →
        2*k+1 ≤ active m (addMask m (mask i) (mask j)) := by
  classical
  obtain ⟨S, size, sep⟩ := packing (k := k) hs hm
  let e := S.equivFin.symm
  let mask := fun i : Nat => if hi : i<S.card then toCube m (e ⟨i,hi⟩).val
                              else toCube m (fun _ => false)
  refine ⟨S.card,mask,size,?_⟩
  intro i j hi hj hne
  have neq : (e ⟨i,hi⟩).val ≠ (e ⟨j,hj⟩).val := by
    intro h
    exact hne (congrArg Fin.val (e.injective (Subtype.ext h)))
  have d := sep _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property neq
  simp only [mask,dif_pos hi,dif_pos hj,cube_distance, Finset.sum_boole]
  exact d

#print axioms cube_packing
end C01BCH
