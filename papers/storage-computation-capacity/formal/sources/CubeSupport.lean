import Compression
import OrientedPairs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace C02CubeSupport
open C01 C02Compression C02Oriented Finset

instance cubeFintype : (n : Nat) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd Bool (Cube n) inferInstance (cubeFintype n)

theorem sum_eq (n) (f : Cube n → Int) : total n f = ∑ x, f x := by
  induction n with
  | zero => change f () = ∑ x : Unit, f x; simp
  | succ n ih =>
    change total n (fun x => f (false,x)) + total n (fun x => f (true,x)) =
      ∑ x : Bool × Cube n, f x
    rw [ih,ih,Fintype.sum_prod_type,Fintype.sum_bool]; omega

def support : (n : Nat) → Cube n → Finset Nat
  | 0, _ => ∅
  | n+1, (false,x) => support n x
  | n+1, (true,x) => insert n (support n x)

theorem support_sub {n} (x : Cube n) : support n x ⊆ range n := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    intro i hi
    apply mem_range.mpr
    cases b with
    | false => have z := mem_range.mp (ih x hi); omega
    | true =>
      rcases mem_insert.mp hi with e | h
      · omega
      · have z := mem_range.mp (ih x h); omega

theorem no_head (n) (x : Cube n) : n ∉ support n x := by
  intro h
  have := mem_range.mp (support_sub x h)
  omega

theorem support_inj (n) : Function.Injective (support n) := by
  induction n with
  | zero => intro x y h; cases x; cases y; rfl
  | succ n ih =>
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    cases a <;> cases b
    · exact congrArg (Prod.mk false) (ih h)
    · exact False.elim ((no_head n x) (h ▸ mem_insert_self n (support n y)))
    · exact False.elim ((no_head n y) (h ▸ mem_insert_self n (support n x)))
    · apply congrArg (Prod.mk true)
      apply ih
      change insert n (support n x) = insert n (support n y) at h
      have e := congrArg (fun u : Finset Nat => u.erase n) h
      simpa [no_head] using e

theorem support_card (n) (x : Cube n) : (support n x).card = active n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    cases b <;> simp [support,active,ih,card_insert_of_not_mem (no_head n x),Nat.add_comm]

theorem diffs (n) (x y : Cube n) :
    (support n x \ support n y).card + (support n y \ support n x).card = hamming n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    let A := support n x
    let B := support n y
    have na : n ∉ A := no_head n x
    have nb : n ∉ B := no_head n y
    have red (U V : Finset Nat) (hn : n∉U) : U \ insert n V = U\V := by
      ext z; by_cases e : z=n
      · subst z; simp [hn]
      · simp [e]
    have ins (U V : Finset Nat) (hn : n∉V) : insert n U \ V = insert n (U\V) := by
      ext z; by_cases e : z=n
      · subst z; simp [hn]
      · simp [e]
    have nAB : n∉A\B := fun h => na (mem_sdiff.mp h).1
    have nBA : n∉B\A := fun h => nb (mem_sdiff.mp h).1
    have h := ih x y
    change (A\B).card + (B\A).card = hamming n x y at h
    cases a <;> cases b
    · change (A\B).card + (B\A).card = 0+hamming n x y
      omega
    · change (A \ insert n B).card + (insert n B \ A).card = 1+hamming n x y
      rw [red _ _ na,ins _ _ na,card_insert_of_not_mem nBA]; omega
    · change (insert n A \ B).card + (B \ insert n A).card = 1+hamming n x y
      rw [red _ _ nb,ins _ _ nb,card_insert_of_not_mem nAB]; omega
    · change (insert n A \ insert n B).card + (insert n B \ insert n A).card = 0+hamming n x y
      rw [insert_sdiff_insert,insert_sdiff_insert,red _ _ na,red _ _ nb]; omega

noncomputable def selected {n} (s : Cube n → Bool) : Finset (Cube n) :=
  univ.filter fun x => s x = true
noncomputable def family {n} (s : Cube n → Bool) : Finset (Finset Nat) :=
  (selected s).image (support n)

theorem size_family {n} (s : Cube n → Bool) : size s = (family s).card := by
  classical
  rw [family,card_image_of_injective _ (support_inj n)]
  simp [size,selected,bit,sum_eq,Finset.sum_boole]

def supportPair (n) (p : Cube n × Cube n) := (support n p.1,support n p.2)

theorem supportPair_inj (n) : Function.Injective (supportPair n) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  exact Prod.ext (support_inj n hp) (support_inj n hq)

noncomputable def close {n} (s : Cube n → Bool) (k : Nat) : Finset (Cube n × Cube n) :=
  univ.filter fun p => s p.1 = true ∧ s p.2 = true ∧ hamming n p.1 p.2 ≤ 2*k

theorem counts_match {n} (s : Cube n → Bool) (k) :
    count 0 (2*k) s s = (close s k).card := by
  classical
  rw [count,pairs_total,sum_eq]
  simp_rw [sum_eq]
  rw [←Fintype.sum_prod_type']
  change ∑ p : Cube n × Cube n, term (s p.1) (s p.2) (C02Compression.cut (2*k) (0 + hamming n p.1 p.2)) = _
  have e (p : Cube n × Cube n) : term (s p.1) (s p.2) (C02Compression.cut (2*k) (0 + hamming n p.1 p.2)) =
    if s p.1 = true ∧ s p.2 = true ∧ hamming n p.1 p.2 ≤ 2*k then (1:Int) else 0 := by
    cases h : s p.1 <;> cases j : s p.2 <;> simp [term,C02Compression.cut]
  simp only [e,Finset.sum_boole,close]

theorem neighborhood_image {n} (s : Cube n → Bool) (k) :
    (close s k).image (supportPair n) = neighborhood (family s) k := by
  classical
  ext p
  obtain ⟨u,v⟩ := p
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (support n x,support n y)=(u,v) from eq)
    obtain ⟨_,hx,hy,hd⟩ := mem_filter.mp hxy
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_image.mpr ⟨x,?_,rfl⟩,mem_image.mpr ⟨y,?_,rfl⟩⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,hx⟩
    · exact mem_filter.mpr ⟨mem_univ _,hy⟩
    · exact (diffs n x y).trans_le hd
  · intro h
    obtain ⟨hs,hd⟩ := mem_filter.mp h
    obtain ⟨hs₁,hs₂⟩ := mem_product.mp hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs₁
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs₂
    refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,(mem_filter.mp hy).2,?_⟩,rfl⟩
    exact (diffs n x y).symm.trans_le hd

theorem count_bound {n k T} (s : Cube n → Bool) (small : ∀x, s x=true → active n x ≤ T) :
    count 0 (2*k) s s ≤ 2 * size s * volume n k * 2^T := by
  classical
  rw [counts_match,size_family]
  have card_eq := card_image_of_injective (close s k) (supportPair_inj n)
  rw [neighborhood_image] at card_eq
  rw [←card_eq]
  have bd := bounded_weight_pairs (u:=range n) (f:=family s) (k:=k) (T:=T)
    (by intro a ha; obtain ⟨x,hx,rfl⟩ := mem_image.mp ha; exact support_sub x)
    (by intro a ha; obtain ⟨x,hx,rfl⟩ := mem_image.mp ha; rw [support_card]; exact small x (mem_filter.mp hx).2)
  rw [card_range] at bd
  exact_mod_cast bd

#print axioms count_bound
end C02CubeSupport
