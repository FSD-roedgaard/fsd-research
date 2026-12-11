import FiveDomain
namespace C03Blocks
open C01 C03DomainHelper C03Rectangle

abbrev Block (X : Type) := List (X × X)

def valSum {X : Type} (f : Wire X) : Block X → Bool
  | [] => false
  | (x,y)::bs => (f x ^^ f y) ^^ valSum f bs

def tabSum {X : Type} {n} (π : X → Cube n) : Block X → BitVec (width n)
  | [] => 0
  | (x,y)::bs => (tab n (π x) ^^^ tab n (π y)) ^^^ tabSum π bs

def valids {X : Type} {n} (π : X → Cube n) (q : Wire X) (b : Block X) :=
  (tabSum π b == 0) && valSum q b

def owns {X : Type} {n} (π : X → Cube n) (v : Bool) : Block X → BitVec (width n)
  | [] => BitVec.allOnes _
  | (x,y)::bs => (sideTab v (π x) &&& sideTab v (π y)) &&& owns π v bs

def covers {X : Type} {n} (π : X → Cube n) (v : Bool) : List (Block X) → BitVec (width n)
  | [] => 0
  | x::xs => owns π v x ||| covers π v xs

theorem hit {X : Type} {n} (π : X → Cube n) (v : Bool) (l : Nat)
    (rs : List (Block X)) (h : (covers π v rs).getLsbD l = true) :
    ∃ r ∈ rs, (owns π v r).getLsbD l = true := by
  induction rs with
  | nil => simp [covers] at h
  | cons b bs ih =>
    simp [covers] at h
    rcases h with h | h
    · exact ⟨b,by simp,h⟩
    · obtain ⟨r,mem,rh⟩ := ih h
      exact ⟨r,by simp [mem],rh⟩

theorem negaff_cancel : ∀ c a b : Bool, ((c ^^ a) ^^ (c ^^ b)) = (a ^^ b) := by decide

theorem parity_aff {X : Type} {n} (π : X → Cube n) (a : Wire (Cube n)) (c : Bool) (m : Nat)
    (eq : ∀ x, a x = (c ^^ (tab n x).getLsbD m)) (b : Block X) :
    valSum (pull π a) b = (tabSum π b).getLsbD m := by
  induction b with
  | nil => simp [valSum,tabSum]
  | cons pair b ih =>
    obtain ⟨x,y⟩ := pair
    simp only [valSum,tabSum,pull,BitVec.getLsbD_xor,eq,negaff_cancel]
    rw [ih]

theorem parity_local {X : Type} {n} (π : X → Cube n) (q a : Wire X) (l : Nat)
    (hl : l < width n) (v : Bool)
    (eq : ∀ x, (tab n (π x)).getLsbD l = v → q x = a x) (b : Block X) :
    (owns π v b).getLsbD l = true → valSum q b = valSum a b := by
  induction b with
  | nil => simp [valSum]
  | cons pair b ih =>
    obtain ⟨x,y⟩ := pair
    intro h
    have bits : ((tab n (π x)).getLsbD l = v ∧ (tab n (π y)).getLsbD l = v) ∧
        (owns π v b).getLsbD l = true := by
      cases e : v <;> simpa [owns,sideTab,e,hl] using h
    simp only [valSum,eq x bits.1.1,eq y bits.1.2,ih bits.2]

theorem check_hard {X : Type} {n} (π : X → Cube n) (q : Wire X) (rs : List (Block X))
    (cert : rs.all (valids π q) = true)
    (neg : covers π false rs = BitVec.allOnes _)
    (pos : covers π true rs ||| (1 : BitVec (width n)) = BitVec.allOnes _) :
    HardOne π q := by
  intro x₀ t ht a ha agree
  obtain ⟨l,hl,c,ev⟩ := aff_rep ht
  obtain ⟨m,_,d,ea⟩ := aff_rep ha
  let side := (tab n (π x₀)).getLsbD l
  have yes : (covers π side rs).getLsbD l = true := by
    cases k : side with
    | false => simp [neg,hl]
    | true =>
      have nz : l ≠ 0 := by
        rintro rfl
        simp [side,tab_zero] at k
      have hh := congrArg (fun v : BitVec (width n) => v.getLsbD l) pos
      simpa [hl,BitVec.getLsbD_one,nz] using hh
  obtain ⟨b,mem,owned⟩ := hit π side l rs yes
  have good := List.all_eq_true.mp cert b mem
  simp only [valids,Bool.and_eq_true,beq_iff_eq] at good
  have partner (x : X) (hx : (tab n (π x)).getLsbD l = side) : q x = pull π a x :=
    agree x (by rw [ev,ev,hx])
  have same := parity_local π q (pull π a) l hl side partner b owned
  rw [parity_aff π a d m ea b, good.1] at same
  simp [good.2] at same
end C03Blocks
