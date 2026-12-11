import BCHSigned
import HammingUpper
import Mathlib.Data.Nat.Log

namespace C02Envelope
open C01
open scoped BigOperators

/-- Construct a concrete set of k groups. The first group takes the remainder.
    Other groups have floor(m/k) coordinates. -/
def sizes (m k : Nat) (i : Fin k) : Nat :=
  m/k + if i.val=0 then m%k else 0

theorem total_size (m k : Nat) (hk : 0<k) : ∑ i : Fin k, sizes m k i = m := by
  let o : Fin k := ⟨0,hk⟩
  have e (i : Fin k) : (i.val=0) ↔ i=o := by
    constructor
    · intro h; apply Fin.ext; exact h
    · rintro rfl; rfl
  simp only [sizes, e, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ o)]
  exact Nat.div_add_mod m k

theorem row_ge (m k : Nat) (i : Fin k) : (m/k+1).log2 ≤ HammingUpper.rows (sizes m k i) := by
  change _ ≤ Nat.log 2 _
  rw [← Nat.log2_eq_log_two]
  apply (Nat.le_log2 (show sizes m k i+1≠0 by omega)).2
  have ht : 2^(m/k+1).log2 ≤ m/k+1 := Nat.log2_self_le (Nat.succ_ne_zero (m/k))
  unfold sizes
  omega

def stored (m k : Nat) := Fintype.card (Σ i : Fin k, HammingUpper.Cells (sizes m k i))

theorem grouped_saving (m k : Nat) (hk : 0<k) :
    stored m k + k*(m/k+1).log2 ≤ m := by
  have low : k*(m/k+1).log2 ≤ ∑ i : Fin k, HammingUpper.rows (sizes m k i) := by
    calc
      _ = ∑ _i : Fin k, (m/k+1).log2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => row_ge m k i)
  have eqn : (∑ i : Fin k, (HammingUpper.rows (sizes m k i) + Fintype.card (HammingUpper.Cells (sizes m k i)))) = ∑ i : Fin k, sizes m k i := Finset.sum_congr rfl (fun _ _ => HammingUpper.length_storage _)
  rw [Finset.sum_add_distrib, total_size m k hk] at eqn
  unfold stored
  rw [Fintype.card_sigma]
  omega

theorem log_quotient (m k : Nat) (hm : 0<m) (hk : 0<k) :
    m.log2 ≤ (m/k+1).log2 + k.log2 + 1 := by
  have hdiv := Nat.div_add_mod m k
  have hrem := Nat.mod_lt m hk
  have hmid : m < k*(m/k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have ha := Nat.lt_log2_self (n:=k)
  have hb := Nat.lt_log2_self (n:=m/k+1)
  have upper : m < 2^(k.log2+1+(m/k+1).log2+1) := by
    calc
      m < k*(m/k+1) := hmid
      _ ≤ 2^(k.log2+1)*2^((m/k+1).log2+1) := Nat.mul_le_mul ha.le hb.le
      _ = _ := by rw [←pow_add]; congr 1
  have hlog := (Nat.log2_lt (Nat.ne_of_gt hm)).2 upper
  omega

theorem explicit_upper (m k : Nat) (hm : 0<m) (hk : 0<k) :
    stored m k + k*m.log2 ≤ m+k*(k.log2+1) := by
  have a := grouped_saving m k hk
  have b := Nat.mul_le_mul_left k (log_quotient m k hm hk)
  rw [show (m/k+1).log2+k.log2+1=(m/k+1).log2+(k.log2+1) by omega,Nat.mul_add] at b
  omega

/-- Actual <=k costs can be padded with constant false gates; the cache space
    contains zero, and all previous wires survive. -/
theorem pad {X : Type} {S : Wire X → Prop} (cs : Closed S) {j k f}
    (hjk : j ≤ k) (hf : Can S j f) : Can S k f := by
  obtain ⟨T,r,tf⟩ := hf
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le hjk
  subst k
  have add : ∀ v : Nat, Can S (j+v) f := by
    intro v
    induction v with
    | zero => exact ⟨T,r,tf⟩
    | succ v ih =>
      obtain ⟨U,ru,uf⟩ := ih
      have cu := runClosed ru cs
      let V := adjoin U (ba zero zero)
      have rr : Run U 1 V := .next cu.nil cu.nil (.nil _)
      exact ⟨V,by simpa [Nat.add_assoc] using runAppend ru rr,Or.inl uf⟩
  exact add u

theorem necessary (m k : Nat) (C : List (Wire (Cube (pairN m))))
    (h : ∀ w, Budget (withCache (Aff _) C) k (pairQ m w)) :
    m ≤ C.length + k*m.log2 + 3*k := by
  have all (w) := h w
  have cheap (w) : Can (withCache (Aff _) C) k (pairQ m w) := by
    obtain ⟨j,hj,hc⟩ := all w
    exact pad (cacheClosed (affClosed _) C) hj hc
  have lower := C01Certified.complete C cheap
  nlinarith only [lower]

/-- A two-sided *physical* finite certificate. The explicit grouped upper has
    a correct decoder by HammingUpper.hamming_product; the lower quantifies
    over every possible cache and unrestricted circuit. -/
theorem finite_envelope (m k : Nat) (hm : 0<m) (hk : 0<k) :
    (stored m k + k*m.log2 ≤ m+k*(k.log2+1)) ∧
    (∀ C : List (Wire (Cube (pairN m))),
      (∀ w, Budget (withCache (Aff _) C) k (pairQ m w)) →
      m ≤ C.length + k*m.log2 + 3*k) :=
  ⟨explicit_upper m k hm hk, necessary m k⟩

#print axioms finite_envelope
end C02Envelope
