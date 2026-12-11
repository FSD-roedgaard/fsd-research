import C01

/-! Coordinate down-compression simultaneously applied to two arbitrary
    Boolean cube families. It weakly increases their number of ordered close
    pairs at every Hamming threshold and preserves individual cardinalities. -/
namespace C02Compression
open C01

def pairs : (n : Nat) → (Cube n → Cube n → Int) → Int
  | 0, f => f () ()
  | n+1, f => pairs n (fun x y => f (false,x) (false,y)) +
      pairs n (fun x y => f (false,x) (true,y)) +
      pairs n (fun x y => f (true,x) (false,y)) +
      pairs n (fun x y => f (true,x) (true,y))

theorem pairs_total (n) (f : Cube n → Cube n → Int) :
    pairs n f = total n (fun x => total n (f x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairs,total,ih,total_add]
    ring

theorem pairs_add {n} (f g : Cube n → Cube n → Int) :
    pairs n (fun x y => f x y + g x y) = pairs n f + pairs n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs,ih]; ring

theorem pairs_mono {n} {f g : Cube n → Cube n → Int} (h : ∀ x y, f x y ≤ g x y) :
    pairs n f ≤ pairs n g := by
  induction n with
  | zero => exact h () ()
  | succ n ih =>
    exact add_le_add (add_le_add (add_le_add (ih (fun x y => h (false,x) (false,y)))
      (ih (fun x y => h (false,x) (true,y)))) (ih (fun x y => h (true,x) (false,y))))
      (ih (fun x y => h (true,x) (true,y)))

def term (a b : Bool) (w : Int) : Int := if a && b then w else 0
def cut (d t : Nat) : Int := if t ≤ d then 1 else 0
def count {n} (e d : Nat) (s t : Cube n → Bool) :=
  pairs n fun x y => term (s x) (t y) (cut d (e + hamming n x y))

def compress : (n : Nat) → Nat → (Cube n → Bool) → Cube n → Bool
  | 0, _, s, x => s x
  | _+1, 0, s, (false,x) => s (false,x) || s (true,x)
  | _+1, 0, s, (true,x) => s (false,x) && s (true,x)
  | n+1, i+1, s, (b,x) => compress n i (fun y => s (b,y)) x

def four (a b c d : Bool) (w v : Int) :=
  term a c w + term a d v + term b c v + term b d w

theorem local_four (a b c d : Bool) (w v : Int) (h : v ≤ w) :
    four a b c d w v ≤ four (a || b) (a && b) (c || d) (c && d) w v := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [four,term] <;> omega

theorem cut_step (d t : Nat) : cut d (t+1) ≤ cut d t := by
  unfold cut; split <;> split <;> omega

theorem split (n e d) (s t : Cube (n+1) → Bool) : count e d s t =
    count (n:=n) e d (fun x => s (false,x)) (fun y => t (false,y)) +
    count (n:=n) (e+1) d (fun x => s (false,x)) (fun y => t (true,y)) +
    count (n:=n) (e+1) d (fun x => s (true,x)) (fun y => t (false,y)) +
    count (n:=n) e d (fun x => s (true,x)) (fun y => t (true,y)) := by
  simp [count,pairs,hamming,Nat.add_assoc]

theorem head (n e d) (s t : Cube (n+1) → Bool) :
    count e d s t ≤ count e d (compress (n+1) 0 s) (compress (n+1) 0 t) := by
  have p := pairs_mono (n:=n) (fun x y : Cube n => local_four
    (s (false,x)) (s (true,x)) (t (false,y)) (t (true,y))
    (cut d (e+hamming n x y)) (cut d (e+1+hamming n x y))
    (by simpa only [Nat.add_right_comm e 1 (hamming n x y)] using cut_step d (e+hamming n x y)))
  simp only [four,pairs_add] at p
  rw [split,split]
  exact p

theorem all_coordinates {n} (i e d) (s t : Cube n → Bool) :
    count e d s t ≤ count e d (compress n i s) (compress n i t) := by
  induction n generalizing i e with
  | zero => exact le_rfl
  | succ n ih =>
    cases i with
    | zero => exact head n e d s t
    | succ i =>
      rw [split,split]
      exact add_le_add (add_le_add (add_le_add (ih i e _ _) (ih i (e+1) _ _))
        (ih i (e+1) _ _)) (ih i e _ _)

def bit (x : Bool) : Int := if x then 1 else 0
def size {n} (s : Cube n → Bool) := total n (fun x => bit (s x))

theorem preserves_size {n} (i) (s : Cube n → Bool) : size (compress n i s) = size s := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero =>
      simp only [size,total,compress,← total_add]
      apply total_congr
      intro x
      cases s (false,x) <;> cases s (true,x) <;> rfl
    | succ i =>
      change size (n:=n) (compress n i (fun x => s (false,x))) +
        size (n:=n) (compress n i (fun x => s (true,x))) = _
      rw [ih,ih]; rfl


/-- The low slice contains the high slice, recursively in every coordinate. -/
def Down : (n : Nat) → (Cube n → Bool) → Prop
  | 0, _ => True
  | n+1, s => Down n (fun x => s (false,x)) ∧ Down n (fun x => s (true,x)) ∧
      ∀ x, s (true,x) = true → s (false,x) = true

def normalize : (n : Nat) → (Cube n → Bool) → Cube n → Bool
  | 0, s, x => s x
  | n+1, s, (b,x) => normalize n (fun y => compress (n+1) 0 s (b,y)) x

theorem normalize_mono {n} {s t : Cube n → Bool} (h : ∀x, s x = true → t x = true) :
    ∀x, normalize n s x = true → normalize n t x = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro ⟨b,x⟩
    apply ih
    intro y
    have l := h (false,y)
    have r := h (true,y)
    cases b with
    | false =>
      simp only [compress,Bool.or_eq_true]
      exact Or.imp l r
    | true =>
      simp only [compress,Bool.and_eq_true]
      exact fun p => ⟨l p.1,r p.2⟩

theorem normalize_down (n) (s : Cube n → Bool) : Down n (normalize n s) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih _,ih _,normalize_mono ?_⟩
    intro x
    simp only [compress]
    cases s (false,x) <;> cases s (true,x) <;> decide

theorem normalize_size (n) (s : Cube n → Bool) : size (normalize n s) = size s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change size (n:=n) (normalize n (fun x => compress (n+1) 0 s (false,x))) +
      size (n:=n) (normalize n (fun x => compress (n+1) 0 s (true,x))) = _
    rw [ih,ih]
    exact preserves_size 0 s

theorem normalize_count {n} (e d) (s t : Cube n → Bool) :
    count e d s t ≤ count e d (normalize n s) (normalize n t) := by
  induction n generalizing e with
  | zero => exact le_rfl
  | succ n ih =>
    apply (head n e d s t).trans
    rw [split,split]
    exact add_le_add (add_le_add (add_le_add (ih e _ _) (ih (e+1) _ _)) (ih (e+1) _ _)) (ih e _ _)

#print axioms all_coordinates
#print axioms preserves_size
#print axioms normalize_down
#print axioms normalize_size
#print axioms normalize_count



/-- Weighted two-family measure for a radial kernel W. No restriction on its sign. -/
def weighted {n} (W : Nat → Int) (e : Nat) (s t : Cube n → Bool) :=
  pairs n fun x y => term (s x) (t y) (W (e + hamming n x y))

theorem weighted_split (n) (W : Nat → Int) (e) (s t : Cube (n+1) → Bool) : weighted W e s t =
    weighted (n:=n) W e (fun x => s (false,x)) (fun y => t (false,y)) +
    weighted (n:=n) W (e+1) (fun x => s (false,x)) (fun y => t (true,y)) +
    weighted (n:=n) W (e+1) (fun x => s (true,x)) (fun y => t (false,y)) +
    weighted (n:=n) W e (fun x => s (true,x)) (fun y => t (true,y)) := by
  simp [weighted,pairs,hamming,Nat.add_assoc]

theorem weighted_head (n) (W : Nat → Int) (anti : ∀j, W (j+1) ≤ W j) (e)
    (s t : Cube (n+1) → Bool) :
    weighted W e s t ≤ weighted W e (compress (n+1) 0 s) (compress (n+1) 0 t) := by
  have p := pairs_mono (n:=n) (fun x y : Cube n => local_four
    (s (false,x)) (s (true,x)) (t (false,y)) (t (true,y))
    (W (e+hamming n x y)) (W (e+1+hamming n x y))
    (by simpa only [Nat.add_right_comm e 1 (hamming n x y)] using anti (e+hamming n x y)))
  simp only [four,pairs_add] at p
  rw [weighted_split,weighted_split]
  exact p

theorem normalize_weighted {n} (W : Nat → Int) (anti : ∀j, W (j+1) ≤ W j) (e)
    (s t : Cube n → Bool) :
    weighted W e s t ≤ weighted W e (normalize n s) (normalize n t) := by
  induction n generalizing e with
  | zero => exact le_rfl
  | succ n ih =>
    apply (weighted_head n W anti e s t).trans
    rw [weighted_split,weighted_split]
    exact add_le_add (add_le_add (add_le_add (ih e _ _) (ih (e+1) _ _)) (ih (e+1) _ _)) (ih e _ _)

theorem normalize_kernel {n} (s t : Cube n → Bool) :
    weighted (fun j => (2:Int)^(n-j)) 0 s t ≤
    weighted (fun j => (2:Int)^(n-j)) 0 (normalize n s) (normalize n t) := by
  apply normalize_weighted
  intro j
  apply pow_le_pow_right₀ (by decide : (1:Int) ≤ 2)
  omega

#print axioms normalize_weighted
#print axioms normalize_kernel
end C02Compression
