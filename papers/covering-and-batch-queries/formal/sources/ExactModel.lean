import SixFromFive
namespace C03.ExactModel
open C01 C01Lift C03.Actual C03.SixFromFive

def center {m} (generators : List (Cube m)) (index : Nat) : Cube m :=
  match generators with
  | [] => origin m
  | a::as => if index.testBit 0 then addMask m (center as (index/2)) a else center as (index/2)

def bank {m} (gens : List (Cube m)) := gens.map (pairQ m)
def space {m} (gens : List (Cube m)) := withCache (Aff (pairN m)) (bank gens)
theorem center_free {m} (gens : List (Cube m)) (i : Nat) : space gens (pairQ m (center gens i)) := by
  induction gens generalizing i with
  | nil => change Aff (pairN m) (pairQ m (origin m)); rw [originQ]; exact (affClosed _).nil
  | cons a gens ih =>
    change adjoin (space gens) (pairQ m a) _
    unfold center
    split
    · right; exact ⟨_,ih _,(pair_xor _ _ _).symm⟩
    · exact Or.inl (ih _)

theorem measured_cancel (m) (a b : Cube m) : addMask m a (addMask m a b)=b := by
  induction m with
  | zero => cases b; rfl
  | succ m ih => obtain ⟨i,a⟩ := a; obtain ⟨j,b⟩ := b; simp [addMask,ih]

theorem raw_lift {m k} {f : Cube (pairN m) → Bool} (gens : List (Cube m)) (h : Can (Aff (pairN m)) k f) :
    Can (space gens) k f := by
  induction gens with
  | nil => exact h
  | cons a as ih => exact ignoreCache ih

theorem compiled {m} (gens : List (Cube m)) (c : Cube m) (i k : Nat)
    (near : active m (addMask m (center gens i) c) ≤ k) : Budget (space gens) k (pairQ m c) := by
  let d := addMask m (center gens i) c
  have residual := raw_lift gens (pairCan m d)
  have use := freeShift (cacheClosed (affClosed _) (bank gens)) residual (center_free gens i)
  rw [pair_xor,measured_cancel] at use
  exact ⟨_,near,use⟩

def two : List (Cube 6) := [C02Slice.mask 7,C02Slice.mask 56,C02Slice.mask 0]
def four : List (Cube 6) := [C02Slice.mask 7,C02Slice.mask 9,C02Slice.mask 18,C02Slice.mask 35]
theorem cover2 : ∀ a b c d e f : Bool, ∃ i : Fin 4,
    active 6 (addMask 6 (center (m := 6) two i.val) (a,b,c,d,e,f,())) ≤ 2 := by decide
theorem cover1 : ∀ a b c d e f : Bool, ∃ i : Fin 16,
    active 6 (addMask 6 (center (m := 6) four i.val) (a,b,c,d,e,f,())) ≤ 1 := by decide

theorem upper_two (c : Cube 6) : Budget (space (m := 6) two) 2 (pairQ 6 c) := by
  obtain ⟨a,b,c,d,e,f,⟨⟩⟩ := c
  obtain ⟨i,hi⟩ := cover2 a b c d e f
  exact compiled (m := 6) two _ i.val 2 hi

theorem upper_one (c : Cube 6) : Budget (space (m := 6) four) 1 (pairQ 6 c) := by
  obtain ⟨a,b,c,d,e,f,⟨⟩⟩ := c
  obtain ⟨i,hi⟩ := cover1 a b c d e f
  exact compiled (m := 6) four _ i.val 1 hi

theorem one_pad {Z} {T : C01.Wire Z → Prop} (cl : Closed T) {f : C01.Wire Z}
    (h : Budget T 1 f) : Can T 1 f := by
  obtain ⟨j,le,out⟩ := h
  have eq : j=0 ∨ j=1 := by omega
  rcases eq with rfl|rfl
  · exact (one_gate_form cl f).mpr (.inl ((zero_can _ _).mp out))
  · exact out

theorem exact_frontier (five : FiveLevel) :
    (∀ p q r : X → Bool, ¬∀ c : Cube 6, Budget (withCache (Aff 12) [p,q,r]) 1 (pairQ 6 c)) ∧
    (∀ c : Cube 6, Budget (space (m := 6) two) 2 (pairQ 6 c)) ∧
    (∀ c : Cube 6, Budget (space (m := 6) four) 1 (pairQ 6 c)) := by
  refine ⟨?_,upper_two,upper_one⟩
  intro p q r h
  exact six_from_five_level five p q r (fun c => one_pad (cacheClosed (affClosed 12) [p,q,r]) (h c))

#print axioms exact_frontier
end C03.ExactModel
