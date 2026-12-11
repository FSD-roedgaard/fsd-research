import Envelope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace C02Compile
open C01 C02Envelope HammingUpper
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

/-- Compiles the physical systematic decoder to the exact same Run syntax as the lower bound. -/
theorem compiled_upper (m k : Nat) (hk : 0<k) :
    ∃ C : List (Wire (Cube (pairN m))), C.length=stored m k ∧
      ∀ w, Can (withCache (Aff _) C) k (pairQ m w) := by
  classical
  let L := sizes m k
  let I := fun g : Fin k => Fin (rows (L g))
  let J := fun g : Fin k => Cells (L g)
  let T := (g : Fin k) × (I g ⊕ J g)
  have card : Fintype.card T = m := by
    change Fintype.card (Σ g, (I g ⊕ J g))=m
    rw [Fintype.card_sigma]
    simp only [Fintype.card_sum,Fintype.card_fin,I,J]
    convert total_size m k hk using 1
    apply Finset.sum_congr rfl
    intro g hg
    simpa only [Cells,Fintype.card_sum,Fintype.card_fin] using length_storage (L g)
  let e : T ≃ Fin m := Fintype.equivOfCardEq (by simpa using card)
  let D := Cube (pairN m)
  let X := fun (g : Fin k) (i : I g) (d : D) => enc (prodAt m (e ⟨g,.inl i⟩) d)
  let Y := fun (g : Fin k) (j : J g) (d : D) => enc (prodAt m (e ⟨g,.inr j⟩) d)
  let H := fun g => canonical (rows (L g)) (extra (L g))
  let cell := fun (u : Σ g, J g) (d : D) =>
    cache (H u.1) (fun i => X u.1 i d) (fun j => Y u.1 j d) u.2
  let C := storeList (fun u => wire (cell u))
  let S := withCache (Aff (pairN m)) C
  have cs : Closed S := cacheClosed (affClosed _) C
  refine ⟨C,by simp [C,storeList,stored,J,L],?_⟩
  intro w
  let A := fun (g : Fin k) (i : I g) => enc (coord m w (e ⟨g,.inl i⟩))
  let B := fun (g : Fin k) (j : J g) => enc (coord m w (e ⟨g,.inr j⟩))
  obtain ⟨dd,rr,heq⟩ := group_product H (fun g => canonical_covers _ _) A B
  let f := fun (g : Fin k) (d : D) => (dd g ⬝ᵥ (fun j => cell ⟨g,j⟩ d)) +
    residual (fun i => X g i d) (fun j => Y g j d) (rr g)
  have hc (g : Fin k) : Can S 1 (wire (f g)) := by
    apply (show Can S 1 (bx (wire (fun d => dd g ⬝ᵥ (fun j => cell ⟨g,j⟩ d)))
      (wire (fun d => residual (fun i => X g i d) (fun j => Y g j d) (rr g)))) → _ from
      fun h => by
        rw [show wire (f g) = bx _ _ from addwire (fun d => dd g ⬝ᵥ (fun j => cell ⟨g,j⟩ d)) (fun d => residual (fun i => X g i d) (fun j => Y g j d) (rr g))]; exact h)
    have hstore : S (wire (fun d => dd g ⬝ᵥ (fun j => cell ⟨g,j⟩ d))) := by
      apply free_sum cs Finset.univ
      exact fun j => constant_select cs _ (cached_mem (affClosed _) C
        (storeList_mem (fun u => wire (cell u)) ⟨g,j⟩)) _
    apply freeShift cs (hp:=hstore)
    cases hr : rr g with
    | none => exact pad cs (by decide : 0≤1) (canZero cs)
    | some u =>
      cases u with
      | inl i =>
        have hp := prodCan m (e ⟨g,.inl i⟩)
        obtain ⟨U,ru,hu⟩ := hp
        obtain ⟨V,rv,hv⟩ := runSim ru (fun _ hh => raw_mem C hh)
        exact ⟨V,rv,by simpa only [residual,X,wire_enc] using hv _ hu⟩
      | inr j =>
        have hp := prodCan m (e ⟨g,.inr j⟩)
        obtain ⟨U,ru,hu⟩ := hp
        obtain ⟨V,rv,hv⟩ := runSim ru (fun _ hh => raw_mem C hh)
        exact ⟨V,rv,by simpa only [residual,Y,wire_enc] using hv _ hu⟩
  have hq : pairQ m w = wire (fun d => ∑ g, f g d) := by
    funext d
    change pairQ m w d = dec _
    rw [← dec_enc (pairQ m w d),query_sum]
    congr 1
    rw [← e.sum_comp (fun i => enc (coord m w i)*enc (prodAt m i d))]
    rw [Fintype.sum_sigma]
    have eqn := heq (fun g i => X g i d) (fun g j => Y g j d)
    apply Eq.trans _ eqn
    apply Finset.sum_congr rfl
    intro g hg
    rw [Fintype.sum_sum_type]
    rfl
  rw [hq]
  simpa using charged_sum cs Finset.univ f hc

def feasible (m k b : Nat) : Prop := ∃ C : List (Wire (Cube (pairN m))),
  C.length=b ∧ ∀ w, Budget (withCache (Aff _) C) k (pairQ m w)

theorem grouped_feasible (m k : Nat) (hk : 0<k) : feasible m k (stored m k) := by
  obtain ⟨C,hc,h⟩ := compiled_upper m k hk
  exact ⟨C,hc,fun w => ⟨k,by omega,h w⟩⟩

noncomputable def optimum (m k : Nat) (hk : 0<k) : Nat := by
  classical
  exact Nat.find (show ∃ b, feasible m k b from ⟨_,grouped_feasible m k hk⟩)

theorem optimum_feasible (m k : Nat) (hk : 0<k) : feasible m k (optimum m k hk) := by
  classical
  exact Nat.find_spec (show ∃ b, feasible m k b from ⟨_,grouped_feasible m k hk⟩)

theorem optimum_le {m k b : Nat} (hk : 0<k) (h : feasible m k b) : optimum m k hk ≤ b := by
  classical
  exact Nat.find_min' (show ∃ n, feasible m k n from ⟨_,grouped_feasible m k hk⟩) h

/-- The numerical quantity here is the actual optimized arbitrary-cache gate model. -/
theorem fixed_envelope (m k : Nat) (hm : 0<m) (hk : 0<k) :
    m ≤ optimum m k hk + k*m.log2 + 3*k ∧
    optimum m k hk + k*m.log2 ≤ m + k*(k.log2+1) := by
  obtain ⟨C,eqn,hc⟩ := optimum_feasible m k hk
  obtain ⟨up,lo⟩ := finite_envelope m k hm hk
  have hl := lo C hc
  have hu := optimum_le hk (grouped_feasible m k hk)
  omega

/-- Fixed-k additive boundedness of the actual optimum, with an explicit constant. -/
theorem fixed_asymptotic (k : Nat) (hk : 0<k) :
    ∃ c : Nat, ∀ m : Nat, 0<m →
      |(optimum m k hk : Int) + (k*m.log2 : Nat) - m| ≤ c := by
  refine ⟨max (3*k) (k*(k.log2+1)),?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := fixed_envelope m k hm hk
  have l := Nat.le_max_left (3*k) (k*(k.log2+1))
  have r := Nat.le_max_right (3*k) (k*(k.log2+1))
  apply abs_le.mpr
  constructor <;> omega

#print axioms compiled_upper
#print axioms fixed_envelope
#print axioms fixed_asymptotic
end C02Compile
