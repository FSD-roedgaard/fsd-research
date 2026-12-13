import MatrixBound
import Characterization

/-! Matching construction with only one cached parity per output row
    for an even query length. Each charged gate is fed directly from the
    initial affine wires. -/
namespace C07Matrix
open C07Elim Finset
open scoped Classical

variable {X I : Type} {m n : ℕ}

private theorem lifted_closed {V : Wire X → Prop} (cv : Closed V) :
    Closed (Lift (ι:=I) V) := by
  constructor
  · exact ⟨_,zero,cv.nil,⟨rfl,by intros; rfl⟩,fun _ _ => rfl⟩
  · rintro f g ⟨u,l,hu,hl,ef⟩ ⟨v,t,hv,ht,eg⟩
    refine ⟨_,bx l t,cv.xor hu hv,⟨?_,?_⟩,?_⟩
    · simp [bx,hl.nil,ht.nil]
    · intro s p; simp only [bx,hl.xor,ht.xor]; exact exchange ..
    · intro x y
      change (f _ ^^ g _) = _
      rw [ef,eg]; exact exchange ..

private theorem products {V : Wire X → Prop} (cv : Closed V) (l : List I)
    {a b : I → Wire X} (ha : ∀ i, V (a i)) (hb : ∀ i, V (b i)) :
    ∃ T, Run V l.length T ∧ ∀ i∈l, T (ba (a i) (b i)) := by
  induction l generalizing V with
  | nil => exact ⟨V,.nil _,by simp⟩
  | cons i l ih =>
    let w := ba (a i) (b i)
    have hw : adjoin V w w := by
      refine Or.inr ⟨zero,cv.nil,?_⟩
      funext x; simp [bx,zero]
    obtain ⟨T,r,t⟩ := ih (adjoinClosed cv w) (fun j => Or.inl (ha j)) (fun j => Or.inl (hb j))
    refine ⟨T,.next (ha i) (hb i) r,?_⟩
    intro j h
    rcases List.mem_cons.mp h with rfl|hj
    · exact carry r hw
    · exact t _ hj

private theorem all_products [Fintype I] {V : Wire X → Prop} (cv : Closed V)
    {a b : I → Wire X} (ha : ∀ i, V (a i)) (hb : ∀ i, V (b i)) :
    ∃ T, Run V (Fintype.card I) T ∧ ∀ i, T (ba (a i) (b i)) := by
  obtain ⟨T,r,t⟩ := products cv univ.toList ha hb
  rw [length_toList,card_univ] at r
  exact ⟨T,r,fun i => t i (by simp)⟩

/-- Offline pairing correction. The theorem below only uses even lengths. -/
def paired (u : Wire I) : List I → Bool
  | [] => false
  | [_] => false
  | a::b::l => (u a && u b) ^^ paired u l

noncomputable def correction (i : Fin m) : Wire (Record m n) :=
  fun A => paired (A i) univ.toList

/-- All entries of the matrix and one correction bit per row,
    closed under free affine combinations. -/
inductive Prepared (m n : ℕ) : Wire (Record m n) → Prop
  | bit (i : Fin m) (j : Fin n) : Prepared m n (fun A => A i j)
  | check (i : Fin m) : Prepared m n (correction i)
  | const (b : Bool) : Prepared m n (fun _ => b)
  | add {f g} : Prepared m n f → Prepared m n g → Prepared m n (bx f g)

abbrev Input (m n : ℕ) := Record m n × Wire (Fin n)

private def Init (m n : ℕ) : Wire (Input m n) → Prop := Lift (Prepared m n)

private theorem iniClosed : Closed (Init m n) :=
  lifted_closed ⟨.const false,fun a b => Prepared.add a b⟩

private def y (j : Fin n) : Wire (Input m n) := fun z => z.2 j

private theorem readY (j : Fin n) : Init m n (y j) :=
  ⟨_,fun s => s j,.const false,⟨rfl,by intros; rfl⟩,by intros; simp [y]⟩

private def mix (i : Fin m) (a b : Fin n) : Wire (Input m n) :=
  fun z => z.1 i a ^^ z.2 b

private theorem readMix (i : Fin m) (a b : Fin n) : Init m n (mix i a b) :=
  ⟨_,fun s => s b,.bit i a,⟨rfl,by intros; rfl⟩,by intros; rfl⟩

private def block (i : Fin m) (l : List (Fin n)) : Wire (Input m n) :=
  fun z => paired (z.1 i) l ^^ l.foldr (fun j q => ((z.1 i j && z.2 j) ^^ q)) false

private theorem split (i : Fin m) (a b : Fin n) (l : List (Fin n)) :
    block i (a::b::l) =
      bx (block i l) (bx (ba (y a) (y b)) (ba (mix i a b) (mix i b a))) := by
  have e (u v x y h r : Bool) :
      (((u && v) ^^ h) ^^ ((u && x) ^^ ((v && y) ^^ r))) =
      ((h ^^ r) ^^ ((x && y) ^^ ((u ^^ y) && (v ^^ x)))) := by
    cases u <;> cases v <;> cases x <;> cases y <;> cases h <;> cases r <;> rfl
  funext z
  simp only [block,bx,ba,y,mix,paired,List.foldr_cons]
  exact e ..

private theorem run_blocks (r : ℕ) (l : List (Fin n)) (len : l.length = 2*r) :
    ∃ T, Run (Init m n) ((m+1)*r) T ∧ ∀ i, T (block i l) := by
  induction r generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst l
    rw [Nat.mul_zero]
    exact ⟨_,.nil _,fun i => iniClosed.nil⟩
  | succ r ih =>
    cases l with
    | nil => simp at len
    | cons a l =>
      cases l with
      | nil => simp at len; omega
      | cons b l =>
        simp only [List.length_cons] at len
        obtain ⟨U,r1,w⟩ := ih l (by omega)
        have cu := runClosed r1 iniClosed
        let cross : Wire (Input m n) := ba (y a) (y b)
        have h1 : U (y a) := carry r1 (readY a)
        have h2 : U (y b) := carry r1 (readY b)
        have cv := adjoinClosed cu cross
        have e : adjoin U cross cross := by
          refine Or.inr ⟨zero,cu.nil,?_⟩
          funext x; simp [bx,zero]
        have hA (i : Fin m) : adjoin U cross (mix i a b) := Or.inl (carry r1 (readMix i a b))
        have hB (i : Fin m) : adjoin U cross (mix i b a) := Or.inl (carry r1 (readMix i b a))
        obtain ⟨T,r2,new⟩ := all_products cv hA hB
        rw [Fintype.card_fin] at r2
        have r3 : Run U (m+1) T := .next h1 h2 r2
        have ct := runClosed r2 cv
        rw [Nat.mul_succ]
        refine ⟨T,concatenate r1 r3,?_⟩
        intro i
        rw [split]
        exact ct.xor (carry r3 (w i)) (ct.xor (carry r2 e) (new i))

/-- One correction bit per row and direct access to all of A suffice.
    Every gate is realized by two affine forms of the available inputs. -/
theorem matrix_upper (m r : ℕ) :
    ∃ T, Run (Lift (ι:=Fin (2*r)) (Prepared m (2*r))) ((m+1)*r) T ∧
      ∀ i, T (action (m:=m) (n:=2*r) i) := by
  obtain ⟨T,run,b⟩ := run_blocks (m:=m) (n:=2*r) r univ.toList (by simp)
  refine ⟨T,run,?_⟩
  intro i
  have first : Init m (2*r) (fun p => correction i p.1) := by
    exact ⟨_,zero,.check i,⟨rfl,by intros; rfl⟩,by intro x y; simp [zero]⟩
  have e : action i = bx (fun p => correction i p.1)
      (block (n:=2*r) i univ.toList) := by
    funext z
    simp [action,dot,bx,block,correction,←Bool.xor_assoc]
  rw [e]
  exact (runClosed run iniClosed).xor (carry run first) (b i)

/-- The optimal number of online ANDs for even query length, minimized
    over all possible matrix-only preprocessing and all valid runs. -/
theorem matrix_even (m r : ℕ) (hm : 0 < m) :
    IsLeast {k : ℕ | ∃ V : Wire (Record m (2*r)) → Prop, ∃ T,
      Run (Lift (ι:=Fin (2*r)) V) k T ∧ ∀ i, T (action i)} ((m+1)*r) := by
  refine ⟨⟨Prepared m (2*r),matrix_upper m r⟩,?_⟩
  rintro k ⟨V,T,p,h⟩
  have le := matrix_bound hm p h
  rw [Nat.add_mul, Nat.one_mul]
  have e : m * (2*r) = 2 * (m*r) := Nat.mul_left_comm .. 
  rw [e] at le
  omega

#print axioms matrix_upper
#print axioms matrix_even
end C07Matrix
