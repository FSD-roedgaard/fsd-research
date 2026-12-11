private theorem ofDigits_eq_sum_general {α : Type*} [CommSemiring α] (b : α) (L : List ℕ) :
    ofDigits b L = (L.mapIdx fun i (a : ℕ) => (a : α) * b ^ i).sum := by
  induction L with
  | nil => rfl
  | cons h t ih =>
    rw [ofDigits, List.mapIdx_cons, List.sum_cons, pow_zero, mul_one, ih]
    congr 1
    rw [List.mapIdx_eq_zipIdx_map, List.mapIdx_eq_zipIdx_map]
    rw [← List.sum_map_mul_left]
    congr 2
    funext pair
    rcases pair with ⟨a, i⟩
    change b * ((a : α) * b ^ i) = (a : α) * b ^ (i + 1)
    rw [_root_.pow_succ]; ac_rfl

theorem ofDigits_eq_sum_mapIdx (b : ℕ) (L : List ℕ) :
    ofDigits b L = (L.mapIdx fun i a => a * b ^ i).sum :=
  ofDigits_eq_sum_general b L

