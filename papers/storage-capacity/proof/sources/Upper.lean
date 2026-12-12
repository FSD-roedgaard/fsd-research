import CoveringLift
import CompileCover
import DirectSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
namespace C04Upper
open Finset HammingUpper
open scoped BigOperators

abbrev Word (m : ℕ) := Fin m → F

def supp {m : ℕ} (x : Word m) : Finset (Fin m) := univ.filter (fun i => x i ≠ 0)
def ball (m k : ℕ) : Finset (Word m) := univ.filter (fun x => (supp x).card ≤ k)

def rowsum {m : ℕ} (v : List (Word m)) (a : Fin v.length → F) : Word m :=
  fun i => ∑ j, a j * v.get j i

private theorem rowsum_cons {m : ℕ} (v : Word m) (vs : List (Word m)) (a : Fin vs.length → F)
    (z : F) : rowsum (v::vs) (Fin.cons z a) = fun i => z*v i + rowsum vs a i := by
  funext i
  simp [rowsum,Fin.sum_univ_succ,Fin.cons_succ]

private theorem witness {m : ℕ} (s : Finset (Word m)) (vs : List (Word m)) (x : Word m)
    (hx : x ∉ C03Cover.holes s vs) :
    ∃ a : Fin vs.length → F, x + rowsum vs a ∉ s := by
  classical
  induction vs generalizing x with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    have he : rowsum ([] : List (Word m)) (fun _ => 0) = 0 := by funext i; simp [rowsum]
    rw [he,add_zero]
    exact hx
  | cons v vs ih =>
    simp only [C03Cover.holes, C03Cover.survive, mem_filter, not_and_or] at hx
    rcases hx with hh|hh
    · obtain ⟨a,ha⟩ := ih x hh
      refine ⟨Fin.cons 0 a,?_⟩
      rw [rowsum_cons]
      simpa using ha
    · obtain ⟨a,ha⟩ := ih (x+v) hh
      refine ⟨Fin.cons 1 a,?_⟩
      rw [rowsum_cons]
      simpa [Pi.add_def,add_assoc] using ha

private theorem nz_one (x : F) (h : x≠0) : x=1 := by
  fin_cases x <;> trivial

private theorem empty_covers {m k : ℕ} (vs : List (Word m))
    (hh : C03Cover.holes (ball m k)ᶜ vs = ∅) :
    C03Compile.Covers (fun j => vs.get j) k := by
  classical
  intro w
  obtain ⟨a,ha⟩ := witness (ball m k)ᶜ vs w (by simp [hh])
  let e := w + rowsum vs a
  have mem : e ∈ ball m k := by simpa [e] using ha
  have wt : (supp e).card ≤ k := (mem_filter.mp mem).2
  refine ⟨a,supp e, wt,?_⟩
  intro i
  have he : (if i∈supp e then (1:F) else 0) = e i := by
    by_cases h : e i=0
    · simp [supp,h]
    · simp [supp,h,nz_one _ h]
  rw [he]
  change w i = rowsum vs a i + (w i + rowsum vs a i)
  rw [add_left_comm, ZModModule.add_self, add_zero]

private theorem ambient_card (m : ℕ) : Fintype.card (Word m) = 2^m := by
  simp [Word,Fintype.card_pi_const,ZMod.card]

theorem ball_ge_choose (m k : ℕ) : m.choose k ≤ (ball m k).card := by
  classical
  let e (s : Finset (Fin m)) : Word m := fun i => if i∈s then 1 else 0
  have eqs (s : Finset (Fin m)) : supp (e s)=s := by
    ext i
    by_cases hi : i∈s <;> simp [e,hi,supp]
  have h := card_le_card_of_injOn (s:=(univ : Finset (Fin m)).powersetCard k) (t:=ball m k) e
    (fun a ha => mem_filter.mpr ⟨mem_univ _,by rw [eqs,(mem_powersetCard.mp ha).2]⟩)
    (fun a _ b _ he => (eqs a).symm.trans ((congrArg supp he).trans (eqs b)))
  simpa using h

private theorem natural_rows (m k b : ℕ)
    (h : (2^m)*(2^m-(ball m k).card)^(2^b) < (2^m)^(2^b)) :
    ∃ G : Fin b → Word m, C03Compile.Covers G k := by
  classical
  obtain ⟨vs,hvs,holes⟩ := C03Cover.greedy (ball m k)ᶜ b
  rw [card_compl,ambient_card] at holes
  have hz : (C03Cover.holes (ball m k)ᶜ vs).card = 0 := by
    by_contra hn
    have h1 : 1≤(C03Cover.holes (ball m k)ᶜ vs).card := by omega
    have h2 := Nat.mul_le_mul_right ((2^m)^(2^b)) h1
    rw [one_mul] at h2
    omega
  subst b
  exact ⟨fun j => vs.get j,empty_covers vs (card_eq_zero.mp hz)⟩


private theorem multiplicative_decay (m u B : ℕ) (hu : u ≤ 2^m)
    (h : (m+1)*2^m ≤ B*u) :
    (2^m)*(2^m-u)^B < (2^m)^B := by
  let N : ℝ := 2^m
  have hn : 0<N := by dsimp [N]; positivity
  have hv : (u:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hu
  have hp : ((m:ℝ)+1)*N ≤ B*(u:ℝ) := by dsimp [N]; exact_mod_cast h
  have first : 1-(u:ℝ)/N ≤ Real.exp (-((u:ℝ)/N)) := by
    linarith [Real.add_one_le_exp (-((u:ℝ)/N))]
  have base : N-(u:ℝ) ≤ N*Real.exp (-((u:ℝ)/N)) := by
    have hh := mul_le_mul_of_nonneg_left first hn.le
    field_simp [hn.ne'] at hh ⊢
    linarith
  have powbd := pow_le_pow_left₀ (sub_nonneg.mpr hv) base B
  have mlog : Real.log N=(m:ℝ)*Real.log 2 := by simp [N, Real.log_pow]
  have loglt : Real.log 2 < 1 := by
    have v := Real.log_lt_sub_one_of_pos (x:=(2:ℝ)) (by norm_num) (by norm_num)
    linarith
  have expbd : N * (Real.exp (-((u:ℝ)/N)))^B < 1 := by
    calc
      _ = Real.exp (Real.log N + (B:ℝ)*(-((u:ℝ)/N))) := by
        rw [Real.exp_add,Real.exp_log hn,Real.exp_nat_mul]
      _ < 1 := Real.exp_lt_one_iff.mpr (by
        rw [mlog]
        have hx : (m:ℝ)+1 ≤ (B*(u:ℝ))/N := (le_div_iff₀ hn).mpr hp
        have hle := mul_le_mul_of_nonneg_left loglt.le (Nat.cast_nonneg m : 0≤(m:ℝ))
        ring_nf at hx ⊢
        linarith)
  have rhs : N*(N-(u:ℝ))^B < N^B := by
    rw [mul_pow] at powbd
    nlinarith [mul_le_mul_of_nonneg_left powbd hn.le,
      mul_lt_mul_of_pos_right expbd (pow_pos hn B)]
  dsimp [N] at rhs
  exact_mod_cast (show ((2^m*(2^m-u)^B : ℕ):ℝ) < (((2^m)^B : ℕ):ℝ) by
    push_cast [Nat.cast_sub hu]
    exact rhs)

theorem rows_of_capacity (m k b : ℕ) (h : (m+1)*2^m ≤ 2^b*m.choose k) :
    ∃ G : Fin b → Word m, C03Compile.Covers G k := by
  have v := ball_ge_choose m k
  have hcard : (ball m k).card ≤ 2^m := by
    rw [←ambient_card m]
    exact card_le_univ _
  apply natural_rows
  apply multiplicative_decay _ _ _ hcard
  exact h.trans (Nat.mul_le_mul_left _ v)

theorem natural (m k b : ℕ)
    (h : (2^m)*(2^m-(ball m k).card)^(2^b) < (2^m)^(2^b)) :
    C03Rate.optimum m k ≤ b := by
  obtain ⟨G,hG⟩ := natural_rows m k b h
  exact C03Rate.minimal (C03Compile.compile G hG)

theorem physical (m k b : ℕ) (h : (m+1)*2^m ≤ 2^b*m.choose k) :
    C03Rate.optimum m k ≤ b := by
  obtain ⟨G,hG⟩ := rows_of_capacity m k b h
  exact C03Rate.minimal (C03Compile.compile G hG)

theorem exists_capacity (m k : ℕ) (hk : k ≤ m) :
    ∃ b : ℕ, (m+1)*2^m ≤ (2^b)*m.choose k ∧ (b:ℝ)*Real.log 2 ≤ m*Real.log 2 - Real.log (m.choose k)
      + Real.log ((m:ℝ)+1) + Real.log 2 := by
  let x := ((m:ℝ)*Real.log 2 - Real.log (m.choose k) + Real.log ((m:ℝ)+1))/Real.log 2
  let b := ⌈x⌉₊
  have hc : 0<(m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hm : 0<(m:ℝ)+1 := by positivity
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (ball m k).card ≤ 2^m := by
    rw [←ambient_card m]; exact card_le_univ _
  have choose_le : (m.choose k:ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (ball_ge_choose m k).trans hcard
  have lg := Real.log_le_log hc choose_le
  rw [Real.log_pow] at lg
  have lgm : 0≤Real.log ((m:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hx : 0≤x := div_nonneg (by linarith) h2.le
  have hceil : x ≤ (b:ℝ) := Nat.le_ceil x
  have hmceil := (div_le_iff₀ h2).mp hceil
  have hl : Real.log (((m:ℝ)+1)*(2:ℝ)^m) ≤ Real.log (((2:ℝ)^b)*(m.choose k:ℝ)) := by
    rw [Real.log_mul hm.ne' (by positivity),Real.log_mul (by positivity) hc.ne',Real.log_pow,
      Real.log_pow]
    linarith
  have hp : ((m:ℝ)+1)*(2:ℝ)^m ≤ ((2:ℝ)^b)*(m.choose k:ℝ) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have hnat : (m+1)*2^m ≤ (2^b)*m.choose k := by exact_mod_cast hp
  have hupper : (b:ℝ)<x+1 := Nat.ceil_lt_add_one hx
  have hres := mul_le_mul_of_nonneg_right hupper.le h2.le
  dsimp [x] at hres
  rw [add_mul,div_mul_cancel₀ _ h2.ne',one_mul] at hres
  exact ⟨b,hnat,hres⟩

theorem log_upper (m k : ℕ) (hk : k ≤ m) :
    (C03Rate.optimum m k : ℝ)*Real.log 2 ≤ m*Real.log 2 - Real.log (m.choose k)
      + Real.log ((m:ℝ)+1) + Real.log 2 := by
  obtain ⟨b,hn,hb⟩ := exists_capacity m k hk
  have hreal : (C03Rate.optimum m k:ℝ) ≤ b := by exact_mod_cast physical m k b hn
  exact (mul_le_mul_of_nonneg_right hreal (Real.log_nonneg (by norm_num))).trans hb

#print axioms exists_capacity
#print axioms rows_of_capacity
#print axioms natural
#print axioms physical
#print axioms log_upper
end C04Upper
