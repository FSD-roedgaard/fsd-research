import Characterization
import Transfer

namespace C07Poly
open C07Elim Finset
open scoped Classical
variable {ι J X : Type}

def bit (x : Bool) : ZMod 2 := if x then 1 else 0
theorem bitxor (x y : Bool) : bit (x ^^ y) = bit x + bit y := by
  cases x <;> cases y <;> decide
theorem bitand (x y : Bool) : bit (x && y) = bit x * bit y := by
  cases x <;> cases y <;> decide
theorem bitinj : Function.Injective bit := by
  intro x y; cases x <;> cases y <;> decide

theorem bitdot [Fintype ι] (x y : Wire ι) :
    bit (dot x y) = ∑ i, bit (x i) * bit (y i) := by
  have h (l : List ι) : bit (l.foldr (fun i a => (x i && y i) ^^ a) false) =
      (l.map (fun i => bit (x i)*bit (y i))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldr_cons,bitxor,bitand,ih,List.map_cons,List.sum_cons]
  rw [dot,h,sum_map_toList]

def pad (y : Wire J) : Wire (ι ⊕ J) := Sum.elim zero y

theorem padded [Fintype ι] [Fintype J] (x : Wire (ι ⊕ J)) (y : Wire J) :
    dot x (pad y) = dot y (partR x) := by
  apply bitinj
  rw [bitdot, bitdot, Fintype.sum_sum_type]
  simp [pad,partR,zero,bit,mul_comm]

theorem pullLeft {f : Wire (Wire ι)} (hf : Aff ι f) :
    Aff (ι ⊕ J) (f ∘ partL) := by
  induction hf with
  | const b => exact .const b
  | var i => exact Aff.var (Sum.inl (β:=J) i)
  | add _ _ i j => exact .add i j

theorem build_from_bank [Fintype ι] [Fintype J] {P : Wire ι → Wire J}
    {t W} (r : Run (Aff ι) t W) (cc : Coords W P) :
    ∃ T, Run (Lift (Aff (ι ⊕ J))) (t+Fintype.card (ι ⊕ J)) T ∧ T (ip (core P)) := by
  obtain ⟨U,run,rep⟩ := pull_run (partL (ι:=ι) (J:=J)) r (fun _ => pullLeft)
  let H := fun x : Wire (ι ⊕ J) => pad (ι:=ι) (P (partL x))
  have cu := runClosed run base_closed
  have wires : Coords U H := by
    rintro (i|j)
    · exact cu.nil
    · exact rep _ (cc j)
  apply synthesize_ip base_closed Aff.var run wires
  simpa only [H,padded,core,Bool.xor_self] using cu.nil

theorem all_products {V : Wire X → Prop} (cv : Closed V) (l : List J)
    (a b : J → Wire X) (ha : ∀ j, V (a j)) (hb : ∀ j, V (b j)) :
    ∃ W, Run V l.length W ∧ ∀ j ∈ l, W (ba (a j) (b j)) := by
  induction l generalizing V with
  | nil => exact ⟨V,.nil V,by simp⟩
  | cons i l ih =>
    let g := ba (a i) (b i)
    obtain ⟨W,r,h⟩ := ih (adjoinClosed cv g) (fun j => Or.inl (ha j)) (fun j => Or.inl (hb j))
    refine ⟨W,.next (ha i) (hb i) r,?_⟩
    intro j hj; rcases List.mem_cons.mp hj with e|e
    · subst j
      exact preserve r (Or.inr ⟨_,cv.nil,by funext x; simp [zero,bx,g]⟩)
    · exact h _ e

def pairs (a b : J → ι) (x : Wire ι) : Wire J := fun j => x (a j) && x (b j)

theorem pairs_bank [Fintype J] (a b : J → ι) :
    ∃ W, Run (Aff ι) (Fintype.card J) W ∧ Coords W (pairs a b) := by
  obtain ⟨W,r,h⟩ := all_products (base_closed (ι:=ι)) (univ : Finset J).toList
    (fun i x => x (a i)) (fun i x => x (b i)) (fun i => Aff.var _) (fun i => Aff.var _)
  rw [length_toList,card_univ] at r
  exact ⟨W,r,fun i => h i (by simp)⟩

theorem parallelogram {f : Wire (Wire ι)} (hf : Aff ι f) (a b : Wire ι) :
    (f (bx a b) ^^ f zero) = (f a ^^ f b) := by
  induction hf with
  | const _ => rfl
  | var i => simp [bx,zero]
  | add _ _ h j => simp only [bx] at *; rw [exchange,h,j,exchange]

theorem separate [Fintype J] {P : Wire ι → Wire J} (hz : P zero = zero)
    (isolates : ∀ j, ∃ a b, P a = zero ∧ P b = zero ∧ P (bx a b) = unitAt j) :
    Essential P := by
  intro s t h
  funext i
  obtain ⟨a,b,ha,hb,hab⟩ := isolates i
  have k := parallelogram h a b
  simp only [ha,hb,hab,hz,dot_unit,dot_zero,Bool.xor_false] at k
  cases e : s i <;> cases d : t i <;> simp_all

theorem pair_separate [Fintype J] (a b : J → ι)
    (ne : ∀ i, a i ≠ b i)
    (distinct : ∀ i j, (a i = a j ∨ a i = b j) → (b i = a j ∨ b i = b j) → i=j) :
    Essential (pairs a b) := by
  have single (v : ι) : pairs a b (unitAt v) = zero := by
    funext i; simp only [pairs,unitAt,zero]
    by_cases h : a i = v
    · have notb : b i ≠ v := by rw [← h]; exact (ne i).symm
      simp [notb]
    · simp [h]
  apply separate (by funext j; rfl)
  intro j
  refine ⟨_,_,single (a j),single (b j),?_⟩
  funext i
  by_cases hij : i=j
  · subst i; simp [pairs,bx,unitAt,ne j,(ne j).symm]
  · by_cases h : a i = a j ∨ a i = b j
    · have g : ¬ (b i = a j ∨ b i = b j) := fun g => hij (distinct i j h g)
      simp [pairs,bx,unitAt,hij,(not_or.mp g).1,(not_or.mp g).2]
    · simp [pairs,bx,unitAt,hij,(not_or.mp h).1,(not_or.mp h).2]

#print axioms build_from_bank
#print axioms pair_separate
end C07Poly
