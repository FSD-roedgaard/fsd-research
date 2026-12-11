import DomainHelper
namespace C03Rectangle
open C01 C03DomainHelper

def width : Nat → Nat
  | 0 => 1
  | n+1 => width n + width n

def tab : (n : Nat) → Cube n → BitVec (width n)
  | 0, _ => 0
  | n+1, (b,x) =>
    let y := tab n x
    ((if b then ~~~y else y) ++ y)

theorem tab_zero : ∀ {n} (x : Cube n), (tab n x).getLsbD 0 = false := by
  have pos : ∀ n, 0 < width n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => change 0 < width n + width n; omega
  intro n
  induction n with
  | zero => rintro ⟨⟩; decide
  | succ n ih =>
    rintro ⟨b,x⟩
    simp only [tab,BitVec.getLsbD_append,if_pos (pos n),ih]

theorem aff_rep : ∀ {n} {a : Wire (Cube n)}, Aff n a →
    ∃ l : Nat, l < width n ∧ ∃ c : Bool, ∀ x, a x = (c ^^ (tab n x).getLsbD l) := by
  intro n
  induction n with
  | zero =>
    intro a _
    refine ⟨0,by decide,a (),?_⟩
    rintro ⟨⟩
    simp [tab]
  | succ n ih =>
    rintro a ⟨b,g,hg,eqn⟩
    obtain ⟨l,hl,c,ev⟩ := ih hg
    cases b with
    | false =>
      refine ⟨l,by change l < width n + width n; omega,c,?_⟩
      rintro ⟨j,x⟩
      simp [eqn,tab,BitVec.getLsbD_append,hl,ev]
    | true =>
      refine ⟨width n+l,by change width n+l < width n + width n; omega,c,?_⟩
      rintro ⟨j,x⟩
      have large : ¬ width n + l < width n := by omega
      cases j <;> simp [eqn,tab,BitVec.getLsbD_append,hl,large,ev]


def rectParity (a b c d : Bool) := (a ^^ b) ^^ (c ^^ d)

structure Rect (X : Type) where
  a : X
  b : X
  c : X
  d : X

def valid {X : Type} {n} (π : X → Cube n) (q : Wire X) (r : Rect X) : Bool :=
  ((((tab n (π r.a) ^^^ tab n (π r.b)) ^^^ (tab n (π r.c) ^^^ tab n (π r.d))) == 0) &&
    rectParity (q r.a) (q r.b) (q r.c) (q r.d))

def sideTab {n} (b : Bool) (x : Cube n) := if b then tab n x else ~~~(tab n x)

def owns {X : Type} {n} (π : X → Cube n) (b : Bool) (r : Rect X) :=
  (sideTab b (π r.a) &&& sideTab b (π r.b)) &&&
  (sideTab b (π r.c) &&& sideTab b (π r.d))

def covered {X : Type} {n} (π : X → Cube n) (b : Bool) : List (Rect X) → BitVec (width n)
  | [] => 0
  | x::xs => owns π b x ||| covered π b xs

theorem member_hit {X : Type} {n} (π : X → Cube n) (b : Bool) (l : Nat)
    (rs : List (Rect X)) (h : (covered π b rs).getLsbD l = true) :
    ∃ r ∈ rs, (owns π b r).getLsbD l = true := by
  induction rs with
  | nil => simp [covered] at h
  | cons r rs ih =>
    simp [covered] at h
    rcases h with h | h
    · exact ⟨r,by simp,h⟩
    · obtain ⟨z,hz,yes⟩ := ih h
      exact ⟨z,by simp [hz],yes⟩

theorem bool_clash : ∀ a b c d k : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = false →
    rectParity (k ^^ a) (k ^^ b) (k ^^ c) (k ^^ d) = true → False := by decide

theorem check_hard {X : Type} {n} (π : X → Cube n) (q : Wire X) (rs : List (Rect X))
    (valids : rs.all (valid π q) = true)
    (neg : covered π false rs = BitVec.allOnes _)
    (pos : covered π true rs ||| (1 : BitVec (width n)) = BitVec.allOnes _) :
    HardOne π q := by
  intro x₀ t ht a ha agree
  obtain ⟨l,hl,c,ev⟩ := aff_rep ht
  obtain ⟨m,hm,d,ea⟩ := aff_rep ha
  let side := (tab n (π x₀)).getLsbD l
  have hit : (covered π side rs).getLsbD l = true := by
    cases k : side with
    | false => simp [neg,hl]
    | true =>
      have nz : l ≠ 0 := by
        rintro rfl
        simp [side,tab_zero] at k
      have hh := congrArg (fun v : BitVec (width n) => v.getLsbD l) pos
      simp [hl,BitVec.getLsbD_one,nz] at hh
      exact hh
  obtain ⟨r,mem,yes⟩ := member_hit π side l rs hit
  have vals := List.all_eq_true.mp valids r mem
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at vals
  obtain ⟨even,odd⟩ := vals
  have eqbit := congrArg (fun v : BitVec (width n) => v.getLsbD m) even
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at eqbit
  have bits : (tab n (π r.a)).getLsbD l = side ∧
      (tab n (π r.b)).getLsbD l = side ∧ (tab n (π r.c)).getLsbD l = side ∧
      (tab n (π r.d)).getLsbD l = side := by
    cases se : side <;> simpa [owns,sideTab,se,hl,and_assoc] using yes
  obtain ⟨aa,ab,ac,ad⟩ := bits
  have partner (z : X) (hz : (tab n (π z)).getLsbD l = side) : q z = a (π z) :=
    agree z (by rw [ev,ev,hz])
  rw [partner r.a aa,partner r.b ab,partner r.c ac,partner r.d ad,ea,ea,ea,ea] at odd
  have hz : ((0 : BitVec (width n)).getLsbD m) = false := by simp
  exact bool_clash _ _ _ _ _ (eqbit.trans hz) odd
end C03Rectangle
