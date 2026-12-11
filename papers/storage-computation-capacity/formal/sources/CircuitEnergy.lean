import Lift
import Compression

/-! Unrestricted physical one-cache-parity bins have high weighted Hamming energy.
    Uses the operational k-AND circuit witness and finite integer Cauchy–Schwarz. -/
namespace C02CircuitEnergy
open C01 C01Lift C02Compression

theorem mono {n} {f g : Cube n → Int} (h : ∀x, f x ≤ g x) : total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact add_le_add (ih (fun x => h (false,x))) (ih (fun x => h (true,x)))

theorem tot_zero (n) : total n (fun _ => (0:Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

theorem nonneg {n} {f : Cube n → Int} (h : ∀x, 0 ≤ f x) : 0 ≤ total n f := by
  rw [← tot_zero n]
  exact mono h

theorem swap (n m : Nat) (f : Cube n → Cube m → Int) :
    total n (fun x => total m (f x)) = total m (fun y => total n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => total m (f (false,x))) + total n (fun x => total m (f (true,x))) = _
    rw [ih,ih,←total_add]
    rfl

theorem cauchy (n : Nat) (f : Cube n → Int) :
    (total n f)^2 ≤ 2^n * total n (fun x => (f x)^2) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a := ih (fun x => f (false,x))
    have b := ih (fun x => f (true,x))
    simp only [total,pow_succ (2:Int) n]
    nlinarith only [a,b,sq_nonneg (total n (fun x => f (false,x)) - total n (fun x => f (true,x)))]

theorem sum_product (m : Nat) (a b : Cube m → Int) :
    (total m a) * (total m b) = total m (fun i => total m (fun j => a i * b j)) := by
  simp only [total_smul]
  calc
    _ = (total m b)*(total m a) := mul_comm _ _
    _ = total m (fun i => (total m b)*a i) := (total_smul _ _).symm
    _ = _ := total_congr fun _ => mul_comm _ _

theorem expand {n m} (f : Cube m → Cube n → Int) :
    total n (fun x => (total m (fun i => f i x))^2) =
      total m (fun i => total m (fun j => total n (fun x => f i x * f j x))) := by
  simp only [pow_two,sum_product]
  rw [swap]
  apply total_congr
  intro i
  exact swap n m _

theorem weightedGram {n m : Nat} (v : Cube m → Cube n → Int) (s : Cube m → Bool)
    (K D : Int) (hD : 0 ≤ D) (w : Cube m → Cube m → Int)
    (correct : ∀i, (2:Int)^n * bit (s i) ≤ K * total n (v i))
    (bound : ∀i j, D * total n (fun x => v i x * v j x) ≤ (2:Int)^n * w i j) :
    D * (size s)^2 ≤ K^2 * total m (fun i => total m (w i)) := by
  let N : Int := 2^n
  have npos : 0<N := by dsimp [N]; positivity
  have spos : 0 ≤ size s := nonneg (fun x => by cases e : s x <;> simp [bit])
  have lo := mono correct
  rw [total_smul,total_smul,swap] at lo
  change N*size s ≤ K * total n _ at lo
  have lo2 := mul_self_le_mul_self (mul_nonneg npos.le spos) lo
  have va := cauchy n (fun x => total m (fun i => v i x))
  rw [expand] at va
  let G := total m (fun i => total m (fun j => total n (fun x => v i x * v j x)))
  change _ ≤ N * G at va
  have t1 : N * (size s)^2 ≤ K^2 * G := by
    apply le_of_mul_le_mul_left _ npos
    calc
      _ = (N*size s)*(N*size s) := by ring
      _ ≤ _ := lo2
      _ = K^2 * (total n (fun x => total m (fun i => v i x)))^2 := by ring
      _ ≤ K^2 * (N*G) := mul_le_mul_of_nonneg_left va (sq_nonneg _)
      _ = _ := by ring
  have upper := mono (fun i => mono (bound i))
  simp only [total_smul] at upper
  change D * G ≤ N * _ at upper
  apply le_of_mul_le_mul_left _ npos
  calc
    _ = D*(N*(size s)^2) := by ring
    _ ≤ D*(K^2*G) := mul_le_mul_of_nonneg_left t1 hD
    _ = K^2*(D*G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (sq_nonneg K)
    _ = _ := by ring

def orient (a : Int) : Int := if 0 ≤ a then 1 else -1

theorem orient_mul (a : Int) : orient a * a = |a| := by
  by_cases h : 0≤a <;> simp [orient,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]

theorem signed_upper (a b z : Int) : orient a * orient b * z ≤ |z| := by
  by_cases h : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [orient,h,hb,le_abs_self,neg_le_abs]

theorem signprod (q a p r b : Bool) :
    sgn (q ^^ (a ^^ p)) * sgn (r ^^ (b ^^ p)) = sgn ((q ^^ a) ^^ (r ^^ b)) := by
  cases q <;> cases a <;> cases p <;> cases r <;> cases b <;> decide

theorem dis (m : Nat) (i j : Cube m) : active m (addMask m i j) = hamming m i j ∧ hamming m i j ≤ m := by
  induction m with
  | zero => exact ⟨rfl,le_refl _⟩
  | succ m ih =>
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    have ⟨e,h⟩ := ih i j
    cases a <;> cases b <;> simp [addMask,active,hamming,e] <;> omega

def energy {m} (s : Cube m → Bool) :=
  total m (fun i => bit (s i) * total m (fun j => bit (s j) * (2:Int)^(m-hamming m i j)))

theorem cluster {m k : Nat} (a : Cube m → Wire (Cube (pairN m)))
    (p : Wire (Cube (pairN m))) (s : Cube m → Bool)
    (aff : ∀ i, s i = true → Aff _ (a i))
    (cor : ∀ i, s i = true → (2:Int)^pairN m ≤ 2^k * |bias (bx (pairQ m i) (bx (a i) p))|) :
    (2:Int)^m * (size s)^2 ≤ 2^(2*k) * energy s := by
  let f := fun i => bx (pairQ m i) (bx (a i) p)
  let v := fun i x => bit (s i) * orient (bias (f i)) * sgn (f i x)
  let n := pairN m
  let w := fun i j => bit (s i) * (bit (s j) * (2:Int)^(m-hamming m i j))
  have vc (i : Cube m) : (2:Int)^n * bit (s i) ≤ 2^k * total n (v i) := by
    simp only [v,total_smul]
    cases h : s i with
    | false =>
      simp [bit]
      exact (tot_zero n).ge
    | true =>
      simp only [bit,if_true,mul_one,one_mul]
      rw [total_smul]
      change _ ≤ _*(orient (bias (f i))*bias (f i))
      rw [orient_mul]
      exact cor i h
  have vb (i j : Cube m) : (2:Int)^m * total n (fun x => v i x * v j x) ≤ (2:Int)^n * w i j := by
    by_cases h : s i = true
    · by_cases hh : s j = true
      · let z := bx (bx (pairQ m i) (a i)) (bx (pairQ m j) (a j))
        have prod : total n (fun x => v i x * v j x) =
            (orient (bias (f i)) * orient (bias (f j))) * bias z := by
          change _ = _ * total n (fun x => sgn (z x))
          rw [← total_smul]
          apply total_congr
          intro x
          have pr := signprod (pairQ m i x) (a i x) (p x) (pairQ m j x) (a j x)
          change sgn (f i x) * sgn (f j x) = sgn (z x) at pr
          dsimp only [v]
          simp only [h,hh,bit,if_true,one_mul]
          change _ = _*sgn (z x)
          rw [←pr]
          ring
        rw [prod]
        simp only [w,h,hh,bit,if_true,one_mul]
        have he := shifted_pair_coherence m i j _ _ (aff i h) (aff j hh)
        rw [(dis m i j).1] at he
        change 2^hamming m i j * |bias z| ≤ (2:Int)^n at he
        have hp : m-hamming m i j + hamming m i j=m := Nat.sub_add_cancel (dis m i j).2
        calc
          _ ≤ 2^m * |bias z| := mul_le_mul_of_nonneg_left (signed_upper _ _ _) (by positivity)
          _ = 2^(m-hamming m i j) * (2^hamming m i j * |bias z|) := by rw [←mul_assoc,←pow_add,hp]
          _ ≤ _ := mul_le_mul_of_nonneg_left he (show (0:Int)≤2^(m-hamming m i j) by positivity)
          _ = _ := mul_comm _ _
      · have hj : s j = false := Bool.eq_false_iff.mpr hh
        simp [v,w,hj,bit,tot_zero]
    · have hi : s i = false := Bool.eq_false_iff.mpr h
      simp [v,w,hi,bit,tot_zero]
  have gram := weightedGram v s (2^k) (2^m) (by positivity) w vc vb
  have p2 : ((2:Int)^k)^2 = 2^(2*k) := by rw [← pow_mul,Nat.mul_comm]
  simpa only [p2,w,total_smul,energy] using gram

theorem circuits {m k : Nat} (C : List (Wire (Cube (pairN m))))
    (cheap : ∀ w, Can (withCache (Aff _) C) k (pairQ m w)) :
    ∃ t : Cube m → Cube C.length, ∀ color : Cube C.length, ∀ s : Cube m → Bool,
      (∀ i, s i = true → t i = color) →
      (2:Int)^m*(size s)^2 ≤ 2^(2*k) * energy s := by
  classical
  choose a t ha hc using (fun w => parity_witness C (cheap w))
  refine ⟨t,?_⟩
  intro color s h
  apply cluster a (cacheParity C color)
  · intro i _; exact ha i
  · intro i hi
    have hh := hc i
    rw [h i hi] at hh
    exact hh

#print axioms circuits
end C02CircuitEnergy

namespace C02CircuitEnergy
open C01 C02Compression

theorem constant (n : Nat) (z : Int) : total n (fun _ => z) = 2^n*z := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,pow_succ]; ring

noncomputable def cell {m b} (t : Cube m → Cube b) (color : Cube b) (i : Cube m) : Bool :=
  by classical exact decide (t i = color)

theorem cell_true {m b} (t : Cube m → Cube b) (color : Cube b) (i : Cube m) :
    cell t color i = true ↔ t i = color := by
  classical
  simp [cell]

open scoped Classical in
theorem onehot (n : Nat) (i : Cube n) :
    total n (fun j => if i=j then (1:Int) else 0) = 1 := by
  classical
  induction n with
  | zero => cases i; simp [total]
  | succ n ih =>
    obtain ⟨b,i⟩ := i
    have ep (a b : Bool) (u v : Cube n) : (((a,u) : Cube (n+1)) = (b,v)) ↔ a=b ∧ u=v := by
      change ((a,u) : Bool × Cube n) = (b,v) ↔ _
      simp
    simp only [total]
    simp_rw [ep]
    cases b <;> simp [ih,tot_zero]

theorem maximum (n : Nat) (f : Cube n → Int) : ∃ x, ∀ y, f y ≤ f x := by
  induction n with
  | zero => exact ⟨(),fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (fun x => f (false,x))
    obtain ⟨v,hv⟩ := ih (fun x => f (true,x))
    change ∀ x, f (false,x) ≤ f (false,u) at hu
    change ∀ x, f (true,x) ≤ f (true,v) at hv
    rcases le_total (f (false,u)) (f (true,v)) with h | h
    · refine ⟨(true,v),?_⟩
      rintro ⟨b,y⟩
      cases b with
      | false => exact (hu y).trans h
      | true => exact hv y
    · refine ⟨(false,u),?_⟩
      rintro ⟨b,y⟩
      cases b with
      | false => exact hu y
      | true => exact (hv y).trans h

theorem large {m b} (t : Cube m → Cube b) :
    ∃ color, (2:Int)^m ≤ 2^b * size (cell t color) := by
  classical
  obtain ⟨color,hm⟩ := maximum b (fun c => size (cell t c))
  refine ⟨color,?_⟩
  have all : total b (fun c => size (cell t c)) = (2:Int)^m := by
    unfold size
    rw [swap]
    calc
      _ = total m (fun _ => (1:Int)) := by
        apply total_congr
        intro i
        calc
          _ = total b (fun c => if t i = c then (1:Int) else 0) := by
            apply total_congr
            intro c
            by_cases h : t i = c <;> simp [cell,bit,h]
          _ = _ := onehot b (t i)
      _ = _ := by rw [constant,mul_one]
  have h := mono hm
  rw [all,constant] at h
  exact h

theorem physical_high_energy {m k : Nat} (C : List (Wire (Cube (pairN m))))
    (cheap : ∀ w, Can (withCache (Aff _) C) k (pairQ m w)) :
    ∃ s : Cube m → Bool, (2:Int)^m ≤ 2^C.length * size s ∧
      (2:Int)^m * (size s)^2 ≤ 2^(2*k) * energy s := by
  classical
  obtain ⟨t,ht⟩ := circuits C cheap
  obtain ⟨color,large⟩ := large t
  exact ⟨cell t color,large,ht color _ (fun i h => (cell_true t color i).1 h)⟩

#print axioms physical_high_energy
end C02CircuitEnergy
