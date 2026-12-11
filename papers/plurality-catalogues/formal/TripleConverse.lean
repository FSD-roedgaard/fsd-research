import RecognitionBridge
import Mathlib.Tactic.FieldSimp

namespace BinaryRecognition
open Finset
open scoped BigOperators
noncomputable section
variable {L I : Type*} [Fintype L] [Fintype I]

private lemma cycle3 (f : L → L → L → ℝ) :
    (∑ a, ∑ b, ∑ c, f b c a) = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

/-- Nonnegative triangle sums plus a nonpositive global edge sum force
all entries of a symmetric zero-diagonal edge table to vanish. -/
theorem triangleSaturation (hn : 5 ≤ Fintype.card L) (d : L → L → ℝ)
    (diag : ∀ a, d a a = 0) (sym : ∀ a b, d a b = d b a)
    (tot : (∑ a, ∑ b, d a b) ≤ 0)
    (tri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 0 ≤ d a b + d a c + d b c) :
    ∀ a b, a ≠ b → d a b = 0 := by
  classical
  let edge (a b c : L) := d a b - (if c=a then d a b else 0) - (if c=b then d a b else 0)
  let T (a b c : L) := edge a b c + edge b c a + edge c a b
  have diff (a b c : L) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
      T a b c = d a b + d a c + d b c := by
    simp [T, edge, h1, h2, h3, h1.symm, h2.symm, h3.symm, sym c a]
    <;> ring
  have nonneg (a b c : L) : 0 ≤ T a b c := by
    by_cases h1 : a = b
    · subst b; by_cases hh : a = c
      · subst c; simp [T,edge,diag]
      · simp [T,edge,diag,hh,Ne.symm hh]
    by_cases h2 : a = c
    · subst c; simp [T,edge,diag,h1,Ne.symm h1]
    by_cases h3 : b = c
    · subst c; simp [T,edge,diag,h1,Ne.symm h1]
    rw [diff _ _ _ h1 h2 h3]
    exact tri _ _ _ h1 h2 h3
  have sumedge (a b : L) : (∑ c, edge a b c) = ((Fintype.card L:ℝ) - 2)*d a b := by
    simp [edge,sum_sub_distrib]; ring
  have sume : (∑ a, ∑ b, ∑ c, edge a b c) ≤ 0 := by
    simp_rw [sumedge, ← mul_sum]
    have hcard : (5:ℝ) ≤ Fintype.card L := by exact_mod_cast hn
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) tot
  have sumt : (∑ a, ∑ b, ∑ c, T a b c) ≤ 0 := by
    simp only [T,sum_add_distrib]
    have h1 := cycle3 edge
    have h2 := cycle3 (fun a b c => edge b c a)
    linarith
  have each (a b c : L) : T a b c = 0 := by
    have h1 := single_le_sum (s:=univ) (fun e _ => nonneg a b e) (mem_univ c)
    have h2 := single_le_sum (s:=univ)
      (fun e _ => sum_nonneg (s:=univ) (fun f _ => nonneg a e f)) (mem_univ b)
    have h3 := single_le_sum (s:=univ) (fun e _ => sum_nonneg (s:=univ)
      (fun f _ => sum_nonneg (s:=univ) (fun g _ => nonneg e f g))) (mem_univ a)
    linarith [nonneg a b c]
  have h := pairRigidity hn d sym 0 (fun a b c h1 h2 h3 => by
    rw [← diff a b c h1 h2 h3]; exact each a b c)
  intro a b hab
  linarith [h a b hab]

private def bit (b : Bool) : ℝ := if b then 1 else 0

lemma pairCount (f : L → Bool) : (∑ a, ∑ b, unequal (f a) (f b)) =
    2*(positives univ f : ℝ)*((Fintype.card L:ℝ) - positives univ f) := by
  classical
  have num : (∑ a, bit (f a)) = (positives univ f : ℝ) := by
    simp [bit, positives, sum_boole]
  have elt (a b : L) : unequal (f a) (f b) =
      bit (f a)*(1-bit (f b)) + bit (f b)*(1-bit (f a)) := by
    cases h1 : f a <;> cases h2 : f b <;> norm_num [unequal,bit]
  simp_rw [elt, sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib]
  simp [num, ← sum_mul, ← mul_sum]
  <;> ring

private lemma splitTriple [DecidableEq L] (f : L → Bool) (a b c : L)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    2*(minority {a,b,c} f : ℝ) =
      unequal (f a) (f b) + unequal (f a) (f c) + unequal (f b) (f c) := by
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
    norm_num [minority,positives,filter_insert,filter_singleton,unequal,ab,ac,bc,ha,hb,hc]

/-- A finite catalogue cannot beat the proposed coefficient. At that
coefficient the all-list condition forces its pair separation probabilities.
The scalar cut budget is discharged for both parities below. -/
theorem extremalPairs (hn : 5 ≤ Fintype.card L) (r : ℝ)
    (cut : ∀ j : ℕ, j ≤ Fintype.card L →
      4*r*(j:ℝ)*((Fintype.card L:ℝ)-j) ≤ Fintype.card L*((Fintype.card L:ℝ)-1))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool)
    (allLists : ∀ S : Finset L, 2 ≤ S.card →
      3*((S.card:ℝ)-1) ≤ 8*r*mean w (fun i => (minority S (q i):ℝ))) :
    ∀ a b, a ≠ b → 2*r*mean w (fun i => unequal (q i a) (q i b)) = 1 := by
  classical
  let N : ℝ := Fintype.card L
  let p (a b : L) := mean w (fun i => unequal (q i a) (q i b))
  let d (a b : L) := 2*r*p a b - (1 - (if b = a then 1 else 0))
  have diag (a : L) : d a a = 0 := by simp [d,p,mean,unequal]
  have sym (a b : L) : d a b = d b a := by simp [d,p,unequal,eq_comm]
  have counted :
      2*r*(∑ a, ∑ b, p a b) ≤ N*(N-1) := by
    have point (i : I) :
        2*r*(∑ a, ∑ b, unequal (q i a) (q i b)) ≤ N*(N-1) := by
      rw [pairCount]
      have hh := cut (positives univ (q i)) (by simpa using positives_le univ (q i))
      dsimp [N]
      linarith
    have he := monotoneMean hw point
    simp only [scalar, constant _ ht, mean_finite_sum] at he
    exact he
  have total : (∑ a, ∑ b, d a b) ≤ 0 := by
    simp only [d,sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true,
      sum_const,card_univ,nsmul_eq_mul, mul_one]
    dsimp [N] at counted
    linarith
  have triangles (a b c : L) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      0 ≤ d a b + d a c + d b c := by
    have card3 : ({a,b,c}:Finset L).card = 3 := by simp [ab,ac,bc]
    have hh := allLists {a,b,c} (by omega)
    rw [card3] at hh
    norm_num at hh
    have he := congrArg (mean w) (funext (fun i => splitTriple (q i) a b c ab ac bc))
    simp only [scalar,plus] at he
    simp [d,Ne.symm ab,Ne.symm ac,Ne.symm bc,p]
    linarith [congrArg (fun x : ℝ => (4*r)*x) he]
  intro a b ab
  have h := triangleSaturation hn d diag sym total triangles a b ab
  simp only [d,p,Ne.symm ab,if_false,sub_zero,sub_eq_zero] at h
  exact h

def scale (m : ℕ) : ℝ := (2*(m:ℝ)-1)/(2*m)

lemma cutBudget {n m : ℕ} (hm : 0 < m) (size : n = 2*m ∨ n+1 = 2*m) (j : ℕ) :
    4*scale m*(j:ℝ)*((n:ℝ)-j) ≤ n*((n:ℝ)-1) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have rs : 0 ≤ scale m := div_nonneg (by linarith) (by linarith)
  rcases size with ev | od
  · have eqn : (n:ℝ)=2*m := by exact_mod_cast ev
    rw [eqn]
    have mx : (j:ℝ)*(2*m-j) ≤ (m:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-m)]
    calc
      _ = 4*scale m*((j:ℝ)*(2*m-j)) := by ring
      _ ≤ 4*scale m*(m:ℝ)^2 := mul_le_mul_of_nonneg_left mx (by linarith)
      _ = _ := by unfold scale; field_simp; ring
  · have eq' : (n:ℝ)+1=2*m := by exact_mod_cast od
    have eqn : (n:ℝ)=2*m-1 := by linarith
    rw [eqn]
    have mx : (j:ℝ)*(2*m-1-j) ≤ (m:ℝ)*(m-1) := by
      rcases (show j+1 ≤ m ∨ m ≤ j by omega) with h | h
      · have h' : (j:ℝ)+1 ≤ m := by exact_mod_cast h
        nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-j-1 by linarith)
          (show 0 ≤ (m:ℝ)-j by linarith)]
      · have h' : (m:ℝ) ≤ j := by exact_mod_cast h
        nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-m by linarith)
          (show 0 ≤ (j:ℝ)-m+1 by linarith)]
    calc
      _ = 4*scale m*((j:ℝ)*(2*m-1-j)) := by ring
      _ ≤ 4*scale m*((m:ℝ)*(m-1)) := mul_le_mul_of_nonneg_left mx (by linarith)
      _ = _ := by unfold scale; field_simp; ring

/-- Exact local recognition at the explicit universal target.
m is the half of the even augmented order M. -/
theorem recognitionUnconditional (hn : 5 ≤ Fintype.card L) {m : ℕ} (hm : 0 < m)
    (size : Fintype.card L = 2*m ∨ Fintype.card L+1 = 2*m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (q : I → L → Bool) :
    (∀ S : Finset L, 2 ≤ S.card →
      3*((S.card:ℝ)-1) ≤ 8*scale m*mean w (fun i => (minority S (q i):ℝ))) ↔
    ((∀ a b, a ≠ b → 2*scale m*mean w (fun i => unequal (q i a) (q i b)) = 1) ∧
     (∀ S : Finset L, 2 ≤ S.card →
      (S.card = 4 → 1 ≤ 16*mean (augWeight (scale m) w)
        (fun i => four (amplitude S (augQuestion q i)))) ∧
      (S.card = 6 → 1 ≤ 16*mean (augWeight (scale m) w)
        (fun i => six (amplitude S (augQuestion q i)))))) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have lo : 0 ≤ scale m := div_nonneg (by linarith) (by linarith)
  have hi : scale m ≤ 1 := (div_le_one (by linarith : 0 < 2*(m:ℝ))).mpr (by linarith)
  constructor
  · intro h
    have hp := extremalPairs hn (scale m) (fun j _ => cutBudget hm size j) w hw ht q h
    exact ⟨hp,(recognition_given_pairs _ lo hi w hw ht q hp).mp h⟩
  · rintro ⟨hp,h⟩
    exact (recognition_given_pairs _ lo hi w hw ht q hp).mpr h

#print axioms recognitionUnconditional

#print axioms extremalPairs

#print axioms triangleSaturation
end
end BinaryRecognition
