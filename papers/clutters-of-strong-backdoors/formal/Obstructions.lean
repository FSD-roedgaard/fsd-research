import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Tauto

/-! Heterogeneous strong backdoors. A clause is its positive and negative variable sets.
    All constructions use finite input sets, even if the ambient variable type is infinite. -/
namespace BooleanCertificates
variable {V : Type*} [DecidableEq V]

abbrev Clause (V : Type*) := Finset V × Finset V
abbrev Formula (V : Type*) := Finset (Clause V)
abbrev Literal (V : Type*) := V × Bool

def occurs (l : Literal V) (C : Clause V) : Prop :=
  if l.2 then l.1 ∈ C.1 else l.1 ∈ C.2
def Normal (C : Clause V) : Prop := ∀ x ∈ C.1, x ∉ C.2
def Normalized (F : Formula V) : Prop := ∀ C ∈ F, Normal C
/-- Convert an occurrence list to positive/negative finite sets, then discard whole
    tautological clauses. An empty clause passes this filter. -/
def pack (L : List (Literal V)) : Clause V :=
  (((L.filter fun l => l.2).map Prod.fst).toFinset,
   ((L.filter fun l => !l.2).map Prod.fst).toFinset)

instance (C : Clause V) : Decidable (Normal C) := by unfold Normal; infer_instance
def normalize (L : List (List (Literal V))) : Formula V :=
  ((L.map pack).toFinset).filter Normal

theorem normalize_normal (L : List (List (Literal V))) : Normalized (normalize L) :=
  fun _ h => (Finset.mem_filter.mp h).2

theorem pack_positive (L : List (Literal V)) (x : V) :
    x ∈ (pack L).1 ↔ (x,true) ∈ L := by
  simp only [pack, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨y,b⟩,⟨hy,rfl⟩,rfl⟩; exact hy
  · exact fun h => ⟨(x,true),⟨h,rfl⟩,rfl⟩

theorem pack_negative (L : List (Literal V)) (x : V) :
    x ∈ (pack L).2 ↔ (x,false) ∈ L := by
  simp only [pack, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨y,b⟩,⟨hy,rfl⟩,rfl⟩; exact hy
  · exact fun h => ⟨(x,false),⟨h,rfl⟩,rfl⟩

def vars (C : Clause V) := C.1 ∪ C.2
def support (F : Formula V) := F.biUnion vars
def Satisfied (C : Clause V) (S : Finset V) (a : V → Bool) : Prop :=
  ∃ x ∈ S, (x ∈ C.1 ∧ a x = true) ∨ (x ∈ C.2 ∧ a x = false)
def Survives (C : Clause V) (S : Finset V) (a : V → Bool) : Prop :=
  ¬ Satisfied C S a
def residual (C : Clause V) (S : Finset V) : Clause V := (C.1 \ S, C.2 \ S)
instance (C : Clause V) (S : Finset V) (a : V → Bool) : Decidable (Survives C S a) := by
  unfold Survives Satisfied
  infer_instance

def restrictFormula (F : Formula V) (S : Finset V) (a : V → Bool) : Formula V :=
  (F.filter fun C => Survives C S a).image fun C => residual C S
def Horn (F : Formula V) : Prop := ∀ C ∈ F, C.1.card ≤ 1
def Binary (F : Formula V) : Prop := ∀ C ∈ F, (vars C).card ≤ 2
def Strong (F : Formula V) (S : Finset V) : Prop :=
  ∀ a : V → Bool, Horn (restrictFormula F S a) ∨ Binary (restrictFormula F S a)

theorem residual_normal (C : Clause V) (S : Finset V) (hC : Normal C) :
    Normal (residual C S) := by
  intro x hx hn
  exact hC x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hn).1

theorem residual_vars (C : Clause V) (S : Finset V) :
    vars (residual C S) = vars C \ S := by
  ext x
  simp only [vars, residual, Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem restriction_variables_subset (C : Clause V) (S : Finset V) :
    vars (residual C S) ⊆ vars C := by
  rw [residual_vars]
  exact fun _ hx => (Finset.mem_sdiff.mp hx).1

theorem surviving_clause_witness (F : Formula V) (S : Finset V) (a : V → Bool) (R : Clause V) :
    R ∈ restrictFormula F S a ↔ ∃ C ∈ F, Survives C S a ∧ residual C S = R := by
  classical
  simp only [restrictFormula, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨C, ⟨hc, ha⟩, hr⟩
    exact ⟨C, hc, ha, hr⟩
  · rintro ⟨C, hc, ha, hr⟩
    exact ⟨C, ⟨hc, ha⟩, hr⟩

theorem retains_empty_clause (F : Formula V) (S : Finset V) (a : V → Bool)
    (mem : (∅, ∅) ∈ F) : (∅, ∅) ∈ restrictFormula F S a := by
  apply (surviving_clause_witness F S a _).mpr
  refine ⟨(∅,∅),mem,?_,?_⟩
  · simp [Survives, Satisfied]
  · simp [residual]

/-- Only the values assigned to members of S are observed. -/
theorem restriction_congr (F : Formula V) (S : Finset V) (a b : V → Bool)
    (agree : ∀ x ∈ S, a x = b x) : restrictFormula F S a = restrictFormula F S b := by
  have same (C : Clause V) : Satisfied C S a ↔ Satisfied C S b := by
    constructor
    · rintro ⟨x,hx,h⟩; exact ⟨x,hx,(agree x hx) ▸ h⟩
    · rintro ⟨x,hx,h⟩; exact ⟨x,hx,(agree x hx).symm ▸ h⟩
  ext R
  simp only [surviving_clause_witness, Survives, same]

def extend (S : Finset V) (b : {x // x ∈ S} → Bool) (x : V) :=
  if hx : x ∈ S then b ⟨x,hx⟩ else false

theorem strong_subtype_assignments (F : Formula V) (S : Finset V) :
    Strong F S ↔ ∀ b : {x // x ∈ S} → Bool,
      Horn (restrictFormula F S (extend S b)) ∨ Binary (restrictFormula F S (extend S b)) := by
  constructor
  · exact fun h b => h (extend S b)
  · intro h a
    let b : {x // x ∈ S} → Bool := fun x => a x.1
    have eqn := restriction_congr F S (extend S b) a (by intro x hx; simp [extend,hx,b])
    exact eqn ▸ h b

theorem restriction_preserves_normalization (F : Formula V) (S : Finset V) (a : V → Bool)
    (h : Normalized F) : Normalized (restrictFormula F S a) := by
  intro C hc
  obtain ⟨R, hr, _, rfl⟩ := (surviving_clause_witness F S a C).mp hc
  exact residual_normal R S (h R hr)

omit [DecidableEq V] in
theorem clause_survival_characterization (C : Clause V) (S : Finset V) (a : V → Bool) :
    Survives C S a ↔
      (∀ x ∈ S, x ∈ C.1 → a x = false) ∧ (∀ x ∈ S, x ∈ C.2 → a x = true) := by
  constructor
  · intro hs
    constructor
    · intro x hx hc
      cases h : a x with
      | false => rfl
      | true => exact (hs ⟨x, hx, Or.inl ⟨hc,h⟩⟩).elim
    · intro x hx hc
      cases h : a x with
      | true => rfl
      | false => exact (hs ⟨x, hx, Or.inr ⟨hc,h⟩⟩).elim
  · rintro ⟨hp,hn⟩ ⟨x,hx,⟨hc,ht⟩ | ⟨hc,hf⟩⟩
    · simp [hp x hx hc] at ht
    · simp [hn x hx hc] at hf

def conflicts (C D : Clause V) := C.1 ∩ D.2 ∪ (C.2 ∩ D.1)
def Misses (S E : Finset V) : Prop := ∀ x ∈ E, x ∉ S
def hits (S E : Finset V) : Prop := ∃ x ∈ E, x ∈ S
def Hits (S : Finset V) (G : Finset (Finset V)) : Prop := ∀ E ∈ G, hits S E

theorem common_falsification_iff_no_assigned_conflict (C D : Clause V) (S : Finset V)
    (hc : Normal C) (hd : Normal D) :
    (∃ a, Survives C S a ∧ Survives D S a) ↔ Misses S (conflicts C D) := by
  constructor
  · rintro ⟨a,h1,h2⟩ x hk hx
    obtain ⟨cp,cn⟩ := (clause_survival_characterization C S a).mp h1
    obtain ⟨dp,dn⟩ := (clause_survival_characterization D S a).mp h2
    simp only [conflicts, Finset.mem_union, Finset.mem_inter] at hk
    rcases hk with ⟨h,h'⟩ | ⟨h,h'⟩
    · simpa [cp x hx h] using dn x hx h'
    · simpa [dp x hx h'] using cn x hx h
  · intro hm
    let a : V → Bool := fun x => decide (x ∈ C.2 ∨ x ∈ D.2)
    have failpos : ∀ x ∈ S, x ∈ C.1 ∨ x ∈ D.1 → a x = false := by
      intro x hx hp
      change decide _ = false
      apply decide_eq_false
      intro hn
      rcases hp with h | h <;> rcases hn with k | k
      · exact hc x h k
      · exact hm x (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,k⟩)) hx
      · exact hm x (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨k,h⟩)) hx
      · exact hd x h k
    refine ⟨a, (clause_survival_characterization C S a).mpr ⟨?_,?_⟩,
      (clause_survival_characterization D S a).mpr ⟨?_,?_⟩⟩
    · exact fun x hx h => failpos x hx (Or.inl h)
    · intro x _ h; simp [a,h]
    · exact fun x hx h => failpos x hx (Or.inr h)
    · intro x _ h; simp [a,h]

def edge (C D : Clause V) (U T : Finset V) := U ∪ T ∪ conflicts C D

def rawEdges (F : Formula V) : Finset (Finset V) :=
  F.biUnion fun C => F.biUnion fun D =>
    (C.1.powersetCard 2).biUnion fun U => ((vars D).powersetCard 3).image fun T => edge C D U T

theorem mem_raw (F : Formula V) (E : Finset V) :
    E ∈ rawEdges F ↔ ∃ C ∈ F, ∃ D ∈ F, ∃ U ⊆ C.1, U.card = 2 ∧
      ∃ T ⊆ vars D, T.card = 3 ∧ edge C D U T = E := by
  simp only [rawEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨C,hC,D,hD,U,⟨hu,nu⟩,T,⟨ht,nt⟩,he⟩
    exact ⟨C,hC,D,hD,U,hu,nu,T,ht,nt,he⟩
  · rintro ⟨C,hC,D,hD,U,hu,nu,T,ht,nt,he⟩
    exact ⟨C,hC,D,hD,U,⟨hu,nu⟩,T,⟨ht,nt⟩,he⟩

theorem misses_edge (C D : Clause V) (U T S : Finset V) :
    Misses S (edge C D U T) ↔ Misses S U ∧ Misses S T ∧ Misses S (conflicts C D) := by
  simp only [Misses, edge, Finset.mem_union, or_imp, forall_and]
  tauto

theorem not_strong_iff_missed_raw_obstruction (F : Formula V) (S : Finset V)
    (norm : Normalized F) : ¬ Strong F S ↔ ∃ E ∈ rawEdges F, Misses S E := by
  classical
  constructor
  · intro hn
    simp only [Strong, Horn, Binary, not_forall, not_or, not_le, exists_prop] at hn
    obtain ⟨a,⟨R,hrm,hr⟩,Q,hqm,hq⟩ := hn
    obtain ⟨C,hc,sc,rfl⟩ := (surviving_clause_witness F S a R).mp hrm
    obtain ⟨D,hd,sd,rfl⟩ := (surviving_clause_witness F S a Q).mp hqm
    change 1 < (C.1 \ S).card at hr
    rw [residual_vars] at hq
    obtain ⟨U,hu,nu⟩ := Finset.exists_subset_card_eq (s := C.1 \ S) (n := 2) (by omega)
    obtain ⟨T,ht,nt⟩ := Finset.exists_subset_card_eq (s := vars D \ S) (n := 3) (by omega)
    refine ⟨edge C D U T, (mem_raw F _).mpr ⟨C,hc,D,hd,U,?_,nu,T,?_,nt,rfl⟩,
       (misses_edge C D U T S).mpr ⟨?_,?_,?_⟩⟩
    · exact fun _ hx => (Finset.mem_sdiff.mp (hu hx)).1
    · exact fun _ hx => (Finset.mem_sdiff.mp (ht hx)).1
    · exact fun _ hx => (Finset.mem_sdiff.mp (hu hx)).2
    · exact fun _ hx => (Finset.mem_sdiff.mp (ht hx)).2
    · exact (common_falsification_iff_no_assigned_conflict C D S (norm _ hc) (norm _ hd)).mp
        ⟨a,sc,sd⟩
  · rintro ⟨E,he,hm⟩ hs
    obtain ⟨C,hc,D,hd,U,hu,nu,T,ht,nt,rfl⟩ := (mem_raw F E).mp he
    obtain ⟨mu,mt,mk⟩ := (misses_edge C D U T S).mp hm
    obtain ⟨a,sc,sd⟩ := (common_falsification_iff_no_assigned_conflict C D S
      (norm _ hc) (norm _ hd)).mpr mk
    rcases hs a with hh | hb
    · have bound := hh _ ((surviving_clause_witness F S a _).mpr ⟨C,hc,sc,rfl⟩)
      have sub : U ⊆ (residual C S).1 := fun x hx => Finset.mem_sdiff.mpr ⟨hu hx, mu x hx⟩
      have := Finset.card_le_card sub
      omega
    · have bound := hb _ ((surviving_clause_witness F S a _).mpr ⟨D,hd,sd,rfl⟩)
      have sub : T ⊆ vars D \ S := fun x hx => Finset.mem_sdiff.mpr ⟨ht hx, mt x hx⟩
      rw [residual_vars] at bound
      have := Finset.card_le_card sub
      omega

theorem strong_iff_hits_raw_obstructions (F : Formula V) (S : Finset V) (h : Normalized F) :
    Strong F S ↔ Hits S (rawEdges F) := by
  classical
  have hn := not_strong_iff_missed_raw_obstruction F S h
  constructor
  · intro hs E he
    by_contra hf
    have missed : Misses S E := fun x hx hsx => hf ⟨x,hx,hsx⟩
    exact (hn.mpr ⟨E,he,missed⟩) hs
  · intro all
    by_contra hs
    obtain ⟨E,he,hm⟩ := hn.mp hs
    obtain ⟨x,hx,hsx⟩ := all E he
    exact hm x hx hsx

theorem conflicts_self (C : Clause V) (n : Normal C) : conflicts C C = ∅ := by
  ext x
  simp only [conflicts, Finset.mem_union, Finset.mem_inter, Finset.not_mem_empty, iff_false]
  rintro (⟨p,h⟩ | ⟨h,p⟩) <;> exact n x p h

theorem large_obstruction_contains_triple (F : Formula V) (n : Normalized F)
    (E : Finset V) (he : E ∈ rawEdges F) (big : 5 < E.card) :
    ∃ Q ∈ rawEdges F, Q.card = 3 ∧ Q ⊆ E := by
  classical
  obtain ⟨C,hc,D,_,U,hu,nu,T,_,nt,rfl⟩ := (mem_raw F E).mp he
  have exists_extra : ∃ x ∈ conflicts C D, x ∉ U ∪ T := by
    by_contra! hn
    have sub : edge C D U T ⊆ U ∪ T := by
      intro x hx
      exact (Finset.mem_union.mp hx).elim id (hn x)
    have h₁ := Finset.card_le_card sub
    have h₂ := Finset.card_union_le U T
    omega
  obtain ⟨x,hx,fresh⟩ := exists_extra
  have cn : x ∈ vars C := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
    · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).1
  have xu : x ∉ U := fun h => fresh (Finset.mem_union_left _ h)
  let Q := insert x U
  have nQ : Q.card = 3 := by simp [Q, Finset.card_insert_of_not_mem xu,nu]
  have tQ : Q ⊆ vars C := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact cn
    · exact Finset.mem_union_left _ (hu hy)
  have eqQ : edge C C U Q = Q := by
    rw [edge, conflicts_self C (n C hc), Finset.union_empty, Finset.union_eq_right.mpr]
    exact Finset.subset_insert x U
  refine ⟨Q, (mem_raw F Q).mpr ⟨C,hc,C,hc,U,hu,nu,Q,tQ,nQ,eqQ⟩, nQ, ?_⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Finset.mem_union_right _ hx
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)

def rankFive (F : Formula V) : Finset (Finset V) :=
  (rawEdges F).filter fun E => E.card ≤ 5

theorem rank_five_edge_bound (F : Formula V) {E : Finset V} (h : E ∈ rankFive F) :
    E.card ≤ 5 := (Finset.mem_filter.mp h).2

theorem hits_raw_iff_hits_rank_five (F : Formula V) (S : Finset V) (n : Normalized F) :
    Hits S (rawEdges F) ↔ Hits S (rankFive F) := by
  constructor
  · exact fun h E he => h E (Finset.mem_filter.mp he).1
  · intro h E he
    by_cases small : E.card ≤ 5
    · exact h E (Finset.mem_filter.mpr ⟨he,small⟩)
    · obtain ⟨Q,hq,nq,sub⟩ := large_obstruction_contains_triple F n E he (by omega)
      obtain ⟨x,hx,hs⟩ := h Q (Finset.mem_filter.mpr ⟨hq,by omega⟩)
      exact ⟨x,sub hx,hs⟩

theorem strong_iff_hits_rank_five (F : Formula V) (S : Finset V) (n : Normalized F) :
    Strong F S ↔ Hits S (rankFive F) :=
  (strong_iff_hits_raw_obstructions F S n).trans (hits_raw_iff_hits_rank_five F S n)

theorem raw_edge_subset_support (F : Formula V) {E : Finset V} (h : E ∈ rawEdges F) :
    E ⊆ support F := by
  obtain ⟨C,hc,D,hd,U,hu,_,T,ht,_,rfl⟩ := (mem_raw F E).mp h
  intro x hx
  rcases Finset.mem_union.mp hx with a | k
  · rcases Finset.mem_union.mp a with u | t
    · exact Finset.mem_biUnion.mpr ⟨C,hc,Finset.mem_union_left _ (hu u)⟩
    · exact Finset.mem_biUnion.mpr ⟨D,hd,ht t⟩
  · rcases Finset.mem_union.mp k with a | b
    · exact Finset.mem_biUnion.mpr ⟨C,hc,Finset.mem_union_left _ (Finset.mem_inter.mp a).1⟩
    · exact Finset.mem_biUnion.mpr ⟨C,hc,Finset.mem_union_right _ (Finset.mem_inter.mp b).1⟩

theorem finite_exact_representation (F : Formula V) (n : Normalized F) :
    ∃ G : Finset (Finset V), (∀ E ∈ G, E ⊆ support F ∧ E.card ≤ 5) ∧
      ∀ S : Finset V, Strong F S ↔ Hits S G :=
  ⟨rankFive F,fun _ he => ⟨raw_edge_subset_support F (Finset.mem_filter.mp he).1,
    rank_five_edge_bound F he⟩,fun S => strong_iff_hits_rank_five F S n⟩

def star : Formula (Fin 5) := {({0,1}, ∅), (∅, {2,3,4})}
theorem star_normal : Normalized star := by unfold Normalized Normal; decide
theorem star_raw : rawEdges star = {Finset.univ} := by decide
theorem sharpness_iff_nonempty (S : Finset (Fin 5)) : Strong star S ↔ S.Nonempty := by
  rw [strong_iff_hits_raw_obstructions star S star_normal, star_raw]
  simp [Hits,hits,Finset.Nonempty]

theorem sharpness_empty_set_fails : ¬ Strong star ∅ := by
  rw [sharpness_iff_nonempty]; simp

theorem sharpness_singletons_succeed (x : Fin 5) : Strong star {x} :=
  (sharpness_iff_nonempty _).mpr ⟨x,Finset.mem_singleton_self x⟩

theorem sharpness_exact_representation_requires_five
    (G : Finset (Finset (Fin 5))) (exactG : ∀ S, Strong star S ↔ Hits S G) :
    ∃ E ∈ G, E.card = 5 := by
  classical
  have existsEdge : G.Nonempty := by
    by_contra! emptyG
    have : Hits ∅ G := fun E he => (emptyG ⟨E,he⟩).elim
    exact sharpness_empty_set_fails ((exactG ∅).mpr this)
  obtain ⟨E,he⟩ := existsEdge
  have full : E = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hx⟩ := (exactG {x}).mp (sharpness_singletons_succeed x) E he
    simpa [Finset.mem_singleton.mp hx] using hy
  exact ⟨E,he,full ▸ (by decide : (Finset.univ : Finset (Fin 5)).card = 5)⟩

#print axioms normalize_normal
#print axioms pack_positive
#print axioms pack_negative
#print axioms retains_empty_clause
#print axioms restriction_congr
#print axioms strong_subtype_assignments
#print axioms restriction_preserves_normalization
#print axioms restriction_variables_subset
#print axioms clause_survival_characterization
#print axioms surviving_clause_witness
#print axioms common_falsification_iff_no_assigned_conflict
#print axioms not_strong_iff_missed_raw_obstruction
#print axioms strong_iff_hits_raw_obstructions
#print axioms large_obstruction_contains_triple
#print axioms hits_raw_iff_hits_rank_five
#print axioms strong_iff_hits_rank_five
#print axioms rank_five_edge_bound
#print axioms raw_edge_subset_support
#print axioms finite_exact_representation
#print axioms sharpness_empty_set_fails
#print axioms sharpness_singletons_succeed
#print axioms sharpness_iff_nonempty
#print axioms sharpness_exact_representation_requires_five
end BooleanCertificates
