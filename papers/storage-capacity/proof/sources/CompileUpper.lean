import C01
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace HammingUpper
abbrev F := ZMod 2
end HammingUpper
namespace C02Compile
open C01 HammingUpper
open scoped BigOperators Matrix

def enc (b : Bool) : F := if b then 1 else 0
def dec (a : F) : Bool := decide (a=1)
theorem dec_enc : ∀ b, dec (enc b)=b := by decide
theorem enc_dec : ∀ a, enc (dec a)=a := by decide
theorem enc_xor : ∀ b c, enc (b ^^ c)=enc b+enc c := by decide
theorem enc_and : ∀ b c, enc (b && c)=enc b*enc c := by decide
theorem dec_add : ∀ a b, dec (a+b)=(dec a ^^ dec b) := by decide
def wire {X : Type} (f : X→F) : Wire X := fun x => dec (f x)

def coord : (m : Nat) → Cube m → Fin m → Bool
  | _+1,(b,t),i => Fin.cases b (coord _ t) i

def prodAt : (m : Nat) → Fin m → Wire (Cube (pairN m))
  | m+1,i => Fin.cases (product (pairN m) 2)
      (fun j => pull (drop (pairN m) 2) (prodAt m j)) i

theorem prodCan (m : Nat) (i : Fin m) : Can (Aff _) 1 (prodAt m i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact productCan (pairN m) 1
    · exact canPull (ih j) (drop (pairN m) 2) skipAff

theorem query_sum (m : Nat) (w : Cube m) (x : Cube (pairN m)) :
    enc (pairQ m w x) = ∑ i, enc (coord m w i)*enc (prodAt m i x) := by
  induction m with
  | zero => simp [pairQ,enc]
  | succ m ih =>
    obtain ⟨v,w⟩ := w
    obtain ⟨a,b,x⟩ := x
    rw [Fin.sum_univ_succ]
    simp only [coord, prodAt, Fin.cases_zero, Fin.cases_succ, pairQ, enc_xor, pull, drop]
    rw [← ih w x]
    cases v <;> cases a <;> cases b <;> simp [enc,product]

theorem raw_mem {X} {S : Wire X → Prop} (C : List (Wire X)) {f} (h : S f) :
    withCache S C f := by
  induction C with
  | nil => exact h
  | cons p ps ih => exact Or.inl ih

theorem cached_mem {X} {S : Wire X → Prop} (cs : Closed S) (C : List (Wire X))
    {f} (h : f∈C) : withCache S C f := by
  induction C with
  | nil => simp at h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with eqn|mem
    · subst f; exact Or.inr ⟨zero,(cacheClosed cs ps).nil,(bx_zero p).symm⟩
    · exact Or.inl (ih mem)

noncomputable def storeList {X I : Type} [Fintype I] (f : I→Wire X) : List (Wire X) :=
  List.ofFn (fun j => f ((Fintype.equivFin I).symm j))
theorem storeList_mem {X I : Type} [Fintype I] (f : I→Wire X) (i) : f i∈storeList f := by
  apply List.mem_ofFn.mpr
  exact ⟨(Fintype.equivFin I) i,by simp⟩

theorem addwire {X} (f g : X→F) : wire (fun x => f x+g x)=bx (wire f) (wire g) :=
  funext (fun _ => dec_add _ _)
theorem wire_enc {X} (f : Wire X) : wire (fun d => enc (f d)) = f := funext (fun _ => dec_enc _)
theorem zerowire {X} : wire (fun _ : X => 0)=zero := rfl

theorem constant_select {X} {S : Wire X → Prop} (cs : Closed S) (f : X→F)
    (hf : S (wire f)) (a : F) : S (wire (fun x => a*f x)) := by
  have choice : ∀ a : F, a=0 ∨ a=1 := by decide
  rcases choice a with rfl|rfl
  · simp only [zero_mul,zerowire]; exact cs.nil
  · simpa using hf

theorem free_sum {X I : Type} {S : Wire X→Prop} (cs : Closed S) (s : Finset I)
    (f : I→X→F) (hh : ∀ i, S (wire (f i))) : S (wire (fun x => ∑ i∈s, f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,zerowire] using cs.nil
  | @insert i s h ih =>
    simp only [Finset.sum_insert h,addwire]
    exact cs.xor (hh i) ih

theorem charged_sum {X I : Type} {S : Wire X→Prop} (cs : Closed S) (s : Finset I)
    (f : I→X→F) (hh : ∀ i, Can S 1 (wire (f i))) :
    Can S s.card (wire (fun x => ∑ i∈s, f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.card_empty,zerowire] using canZero cs
  | @insert i s h ih =>
    simp only [Finset.sum_insert h,Finset.card_insert_of_not_mem h,addwire]
    simpa [Nat.add_comm] using canXor cs (hh i) ih

def feasible (m k b : Nat) : Prop := ∃ C : List (Wire (Cube (pairN m))),
  C.length=b ∧ ∀ w, Budget (withCache (Aff _) C) k (pairQ m w)

end C02Compile
