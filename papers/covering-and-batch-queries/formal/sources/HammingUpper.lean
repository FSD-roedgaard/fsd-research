import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! Physical systematic check bits and one-coordinate
    decoding for arbitrary products of groups. All arithmetic is F₂. -/
namespace HammingUpper
open scoped BigOperators Matrix
abbrev F := ZMod 2
section Block
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def syn (H : J → I → F) (a : I → F) (b : J → F) : I → F :=
  fun i => a i + ∑ j, b j * H j i
/-- One physically stored F₂ symbol per nonpivot position j. -/
def cache (H : J → I → F) (x : I → F) (y : J → F) (j : J) : F := y j + H j ⬝ᵥ x

def Covers (H : J → I → F) := ∀ t : I → F,
  t = 0 ∨ (∃ i, t=Pi.single i 1) ∨ ∃ j, t=H j

def residual (x : I → F) (y : J → F) : Option (I ⊕ J) → F
  | none => 0
  | some (.inl i) => x i
  | some (.inr j) => y j

omit [DecidableEq I] [DecidableEq J] in
theorem systematic_id (H : J → I → F) (a x : I → F) (b y : J → F) :
    (b ⬝ᵥ cache H x y) + (syn H a b ⬝ᵥ x) = (a ⬝ᵥ x) + (b ⬝ᵥ y) := by
  classical
  simp only [cache,syn,dotProduct,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  have h : (∑ i, ∑ j, b j * H j i * x i) = ∑ j, ∑ i, b j * (H j i * x i) := by
    rw [Finset.sum_comm]; simp only [mul_assoc]
  rw [h]
  generalize (∑ j, ∑ i, b j * (H j i * x i)) = t
  calc
    _ = (∑ i, a i * x i) + (∑ j, b j * y j) + (t + t) := by ac_rfl
    _ = _ := by simp [ZModModule.add_self]

/-- Both the parity mask of stored cells and the residual index are selected
    by the public query, before quantification over the raw data values. -/
theorem one_group (H : J → I → F) (cover : Covers H) (a : I → F) (b : J → F) :
    ∃ d : J → F, ∃ repair : Option (I ⊕ J), ∀ x y,
      (a ⬝ᵥ x) + (b ⬝ᵥ y) = (d ⬝ᵥ cache H x y) + residual x y repair := by
  classical
  rcases cover (syn H a b) with hz | ⟨i,hi⟩ | ⟨j,hj⟩
  · refine ⟨b,none,?_⟩; intro x y
    simpa only [hz,zero_dotProduct,add_zero,residual] using (systematic_id H a x b y).symm
  · refine ⟨b,some (.inl i),?_⟩; intro x y
    simpa only [hi,single_dotProduct,one_mul,residual] using (systematic_id H a x b y).symm
  · refine ⟨b+Pi.single j 1,some (.inr j),?_⟩; intro x y
    rw [←systematic_id H a x b y,hj,add_dotProduct,single_dotProduct,one_mul]
    simp only [residual,cache]
    generalize H j ⬝ᵥ x = t
    calc
      _ = (b ⬝ᵥ cache H x y) + t + (y j + y j) := by simp [ZModModule.add_self]
      _ = _ := by ac_rfl

/-- The systematic generator maps free coefficients to their check-zero codeword. -/
def generator (H : J → I → F) : (J → F) →ₗ[F] ((I → F) × (J → F)) :=
  ((Matrix.of (fun i j => H j i)).mulVecLin).prod LinearMap.id

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem generator_inj (H : J → I → F) : Function.Injective (generator H) := by
  intro a b h; exact congrArg Prod.snd h

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem code_dimension (H : J → I → F) :
    Module.finrank F (LinearMap.range (generator H)) = Fintype.card J := by
  rw [← (LinearEquiv.ofInjective (generator H) (generator_inj H)).finrank_eq]
  exact Module.finrank_fintype_fun_eq_card F

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem code_eq_kernel (H : J → I → F) (a : I → F) (b : J → F) :
    (a,b) ∈ LinearMap.range (generator H) ↔ syn H a b = 0 := by
  classical
  constructor
  · rintro ⟨c,h⟩
    have h1 := congrArg Prod.fst h
    have h2 : c=b := congrArg Prod.snd h
    subst c
    change (Matrix.of (fun i j => H j i)).mulVec b = a at h1
    subst a
    funext i
    simp only [syn,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply]
    rw [show (∑ j, H j i * b j) = ∑ j, b j * H j i by apply Finset.sum_congr rfl; intro j _; rw [mul_comm]]
    exact ZModModule.add_self _
  · intro h
    refine ⟨b,Prod.ext ?_ rfl⟩
    funext i
    have hi := congrFun h i
    change a i + (∑ j, b j * H j i) = 0 at hi
    change (∑ j, H j i * b j) = a i
    rw [show (∑ j, H j i * b j) = ∑ j, b j * H j i by apply Finset.sum_congr rfl; intro j _; rw [mul_comm]]
    exact (neg_eq_iff_add_eq_zero.mpr hi).symm.trans (ZMod.neg_eq_self_mod_two _)
end Block

section Groups
variable {G : Type*} [Fintype G] {I J : G → Type*}
variable [∀g,Fintype (I g)] [∀g,Fintype (J g)] [∀g,DecidableEq (I g)] [∀g,DecidableEq (J g)]
/-- The global cache is indexed by Σ g, J g, and the repair has at most one
    selected pair-product in each group. No global averaging of repairs. -/
theorem group_product (H : ∀g,J g → I g → F) (cover : ∀g,Covers (H g))
    (a : ∀g,I g → F) (b : ∀g,J g → F) :
    ∃ d : ∀g,J g → F, ∃ rep : ∀g,Option (I g ⊕ J g),
    ∀ (x : ∀g,I g → F) (y : ∀g,J g → F),
      (∑ g, ((a g ⬝ᵥ x g) + (b g ⬝ᵥ y g))) =
      ∑ g, ((d g ⬝ᵥ cache (H g) (x g) (y g)) + residual (x g) (y g) (rep g)) := by
  classical
  choose d rep eqn using fun g => one_group (H g) (cover g) (a g) (b g)
  refine ⟨d,rep,?_⟩
  intro x y
  apply Finset.sum_congr rfl
  intro g _
  exact eqn g (x g) (y g)
omit [∀g,DecidableEq (J g)] in
theorem physical_bits : Fintype.card (Sigma J) = ∑ g, Fintype.card (J g) := Fintype.card_sigma
end Groups
section Canonical
abbrev V (r : Nat) := Fin r → F
abbrev Missing (r : Nat) := {v : V r // v ≠ 0 ∧ ∀i, v ≠ Pi.single i 1}

def named (r : Nat) : Unit ⊕ (Fin r ⊕ Missing r) → V r
  | .inl _ => 0
  | .inr (.inl i) => Pi.single i 1
  | .inr (.inr m) => m.val

theorem unit_ne_zero {r} (i : Fin r) : (Pi.single i 1 : V r) ≠ 0 := by
  intro eqn
  have h := congrFun eqn i
  simp at h

theorem units_inj {r} (i j : Fin r) (h : (Pi.single i 1 : V r) = Pi.single j 1) : i = j := by
  by_contra hn
  have hh := congrFun h i
  simp [Pi.single_eq_of_ne hn] at hh

theorem named_bijective (r : Nat) : Function.Bijective (named r) := by
  constructor
  · intro a b eqn
    rcases a with u | i | k <;> rcases b with v | j | h
    · congr
    · exact (unit_ne_zero j eqn.symm).elim
    · exact (h.property.1 eqn.symm).elim
    · exact (unit_ne_zero i eqn).elim
    · exact congrArg (fun t => Sum.inr (Sum.inl t)) (units_inj i j eqn)
    · exact (h.property.2 i eqn.symm).elim
    · exact (k.property.1 eqn).elim
    · exact (k.property.2 j eqn).elim
    · exact congrArg (fun t => Sum.inr (Sum.inr t)) (Subtype.ext eqn)
  · intro t
    by_cases hz : t=0
    · exact ⟨.inl (),hz.symm⟩
    by_cases hu : ∃ i, t=Pi.single i 1
    · obtain ⟨i,hi⟩ := hu; exact ⟨.inr (.inl i),hi.symm⟩
    exact ⟨.inr (.inr ⟨t,hz,fun i hi => hu ⟨i,hi⟩⟩),rfl⟩

theorem missing_count (r : Nat) : 1 + (r + Fintype.card (Missing r)) = 2^r := by
  have h := Fintype.card_congr (Equiv.ofBijective (named r) (named_bijective r))
  simpa [Fintype.card_sum,V,Fintype.card_fun,ZMod.card] using h

/-- An arbitrary number of surplus positions may repeat a column (here zero). -/
def canonical (r t : Nat) : Missing r ⊕ Fin t → V r
  | .inl m => m.val
  | .inr _ => 0

theorem canonical_covers (r t : Nat) : Covers (canonical r t) := by
  intro v
  obtain ⟨h,eqn⟩ := (named_bijective r).2 v
  rcases h with u | i | k
  · exact Or.inl eqn.symm
  · exact Or.inr (Or.inl ⟨i,eqn.symm⟩)
  · exact Or.inr (Or.inr ⟨.inl k,eqn.symm⟩)

theorem canonical_storage (r t : Nat) :
    r + Fintype.card (Missing r ⊕ Fin t) = 2^r - 1 + t := by
  have h := missing_count r
  rw [Fintype.card_sum,Fintype.card_fin]
  omega
abbrev rows (length : Nat) := Nat.log 2 (length+1)
abbrev extra (length : Nat) := length+1 - 2^(rows length)
abbrev Cells (length : Nat) := Missing (rows length) ⊕ Fin (extra length)

theorem length_storage (length : Nat) :
    rows length + Fintype.card (Cells length) = length := by
  have h := canonical_storage (rows length) (extra length)
  have fits : 2^(rows length) ≤ length+1 := Nat.pow_log_le_self _ (by omega)
  have pos : 0 < 2^(rows length) := Nat.pow_pos (by decide)
  change rows length + Fintype.card (Cells length) = 2^(rows length)-1+(length+1-2^(rows length)) at h
  omega

/-- For each chosen group length the cache size is length−floor(log₂(length+1)). -/
theorem logarithmic_bits (length : Nat) :
   Fintype.card (Cells length) = length - rows length := by
  have h := length_storage length; omega
end Canonical

section Physical
variable {G : Type*} [Fintype G]
theorem product_pick {I J : Type*} (x₁ x₂ : I → F) (y₁ y₂ : J → F) (rep : Option (I ⊕ J)) :
    residual (x₁*x₂) (y₁*y₂) rep = residual x₁ y₁ rep * residual x₂ y₂ rep := by
  cases rep with
  | none => simp [residual]
  | some side => cases side <;> rfl

/-- A complete construction on raw pairs: one physical cached bit per element
    of Σ g, Cells(L g); the only fresh product per group multiplies two raw
    bits at a query-only index. The none case is zero and needs no AND. -/
theorem hamming_product (L : G → Nat)
    (a : ∀ g, Fin (rows (L g)) → F) (b : ∀g, Cells (L g) → F) :
    Fintype.card (Σ g, Cells (L g)) = (∑ g, (L g - rows (L g))) ∧
    ∃ d : ∀g, Cells (L g) → F, ∃ rep : ∀g, Option (Fin (rows (L g)) ⊕ Cells (L g)),
    ∀ (x₁ x₂ : ∀g, Fin (rows (L g)) → F) (y₁ y₂ : ∀g, Cells (L g) → F),
      (∑ g, ((a g ⬝ᵥ (x₁ g*x₂ g)) + (b g ⬝ᵥ (y₁ g*y₂ g)))) =
      ∑ g, ((d g ⬝ᵥ cache (canonical (rows (L g)) (extra (L g)))
                      (x₁ g*x₂ g) (y₁ g*y₂ g)) +
             residual (x₁ g) (y₁ g) (rep g) * residual (x₂ g) (y₂ g) (rep g)) := by
  constructor
  · rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun g _ => logarithmic_bits (L g))
  · obtain ⟨d,rep,h⟩ := group_product (fun g => canonical (rows (L g)) (extra (L g)))
      (fun g => canonical_covers (rows (L g)) (extra (L g))) a b
    refine ⟨d,rep,?_⟩
    intro x₁ x₂ y₁ y₂
    simpa only [product_pick] using h (fun g => x₁ g*x₂ g) (fun g => y₁ g*y₂ g)
end Physical
#print axioms hamming_product
#print axioms code_eq_kernel
#print axioms code_dimension
#print axioms logarithmic_bits
#print axioms canonical_storage
#print axioms canonical_covers
#print axioms systematic_id
#print axioms group_product
end HammingUpper
