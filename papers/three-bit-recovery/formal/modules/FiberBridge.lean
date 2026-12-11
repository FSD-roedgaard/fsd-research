import CoefficientChecks
import SignedCertificate

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery.FiberBridge
open Recovery

 
def allPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i.val,j.val)))

theorem sum_flatMap_map [AddMonoid M] (L : List α) (f : α → List β) (g : β → M) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem sum_allPairs [AddCommMonoid M] (n : ℕ) (g : ℕ × ℕ → M) :
    ((allPairs n).map g).sum = ∑ i : Fin n, ∑ j : Fin n, g (i.val,j.val) := by
  rw [allPairs,sum_flatMap_map]
  simp only [List.map_map, Function.comp_def, ←List.ofFn_eq_map, List.sum_ofFn,List.map_ofFn]

 
theorem perm_from_packed {p q : List α} (code : α → ℕ) (decode : ℕ → α)
    (hp : ∀ x ∈ p, decode (code x) = x) (hq : ∀ x ∈ q, decode (code x) = x)
    (h : (p.map code).mergeSort (· ≤ ·) = (q.map code).mergeSort (· ≤ ·)) : p.Perm q := by
  have s := (List.mergeSort_perm (p.map code) (· ≤ ·)).symm
  rw [h] at s
  have t := List.Perm.map decode (s.trans (List.mergeSort_perm (q.map code) (· ≤ ·)))
  simp only [List.map_map] at t
  have a : p.map (decode ∘ code) = p := (List.map_congr_left (g:=id) hp).trans (by simp)
  have b : q.map (decode ∘ code) = q := (List.map_congr_left (g:=id) hq).trans (by simp)
  simpa only [a,b] using t

 
def tablePolynomial (keys : List ℕ) (w : ℕ → List I) (coef : ℕ → ℂ) : Polynomial I :=
  (keys.map fun k => Finsupp.single (w k) (coef k)).sum

theorem evalTable {H : Type*} [Fintype H] [DecidableEq H] (O : I → Mat H)
    (keys : List ℕ) (w : ℕ → List I) (coef : ℕ → ℂ) :
    evaluate O (tablePolynomial keys w coef) = (keys.map fun k => coef k • wordValue O (w k)).sum := by
  induction keys with
  | nil => simp [tablePolynomial]
  | cons a keys ih =>
    simpa only [tablePolynomial,List.map_cons,List.sum_cons,map_add,evaluate_single] using (congrArg (fun A => coef a • wordValue O (w a) + A) ih)

 
theorem tableGram {H I : Type*} [Fintype H] [DecidableEq H]
    (O : I → Mat H) (herm : ∀ i,(O i).IsHermitian) (sq : ∀ i,O i * O i = 1)
    (n : ℕ) (keys : List ℕ) (fiber : ℕ → List (ℕ×ℕ))
    (w : ℕ → List ℕ) (letter : ℕ → I) (entry : ℕ×ℕ → ℂ) (coef : ℕ → ℂ)
    (complete : (keys.flatMap fiber).Perm (allPairs n))
    (grouped : ∀ k ∈ keys, ∀ p ∈ fiber k, CoeffKernel.reduced (w p.1) (w p.2) = w k)
    (values : ∀ k ∈ keys, coef k = ((fiber k).map entry).sum) :
    evaluate O (tablePolynomial keys (fun k => (w k).map letter) coef) =
      gramValue (fun i j : Fin n => entry (i.val,j.val)) (fun i => wordValue O ((w i.val).map letter)) := by
  let V := fun p : ℕ×ℕ => entry p • wordValue (fun a => O (letter a)) (CoeffKernel.reduced (w p.1) (w p.2))
  have hs (k : ℕ) (hk : k ∈ keys) :
      coef k • wordValue O ((w k).map letter) = ((fiber k).map V).sum := by
    rw [values k hk,←word_substitute O letter,List.sum_smul]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    simp [V,grouped k hk p hp]
  rw [evalTable]
  calc
    _ = (keys.map (fun k => ((fiber k).map V).sum)).sum := congrArg List.sum (List.map_congr_left hs)
    _ = ((keys.flatMap fiber).map V).sum := (sum_flatMap_map keys fiber V).symm
    _ = ((allPairs n).map V).sum := (complete.map V).sum_eq
    _ = _ := by
      rw [sum_allPairs,gramValue]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      dsimp [V,CoeffKernel.reduced]
      rw [←word_substitute O letter,←word_substitute O letter]
      rw [product_reduced (fun a => O (letter a)) (fun a => herm _) (fun a => sq _)]

 
theorem orbitTransfer {H I : Type*} [Fintype H] [DecidableEq H] (O : I → Mat H)
    (keys : List ℕ) (w : ℕ → List ℕ) (idx : ℕ → ℕ) (back letter : ℕ → I) (c : ℕ → ℂ)
    (perm : (keys.map idx).Perm keys)
    (inverse : ∀ k∈keys, (w (idx k)).map back = (w k).map letter) :
    evaluate O (tablePolynomial keys (fun k=>(w k).map letter) (fun k=>c (idx k))) =
      evaluate O (tablePolynomial keys (fun k=>(w k).map back) c) := by
  rw [evalTable,evalTable]
  let g := fun k => c k • wordValue O ((w k).map back)
  have e := (perm.map g).sum_eq
  rw [List.map_map] at e
  rw [←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  simp [g,inverse k hk]

theorem table_add (keys : List ℕ) (w : ℕ → List I) (f g : ℕ → ℂ) :
    tablePolynomial keys w (fun k=>f k + g k) = tablePolynomial keys w f + tablePolynomial keys w g := by
  simp only [tablePolynomial,Finsupp.single_add,List.sum_map_add]

theorem table_zero (keys : List ℕ) (w : ℕ → List I) :
    tablePolynomial keys w (fun _=>0)=0 := by
  induction keys with
  | nil => rfl
  | cons a keys ih => simp [tablePolynomial] at ih ⊢

theorem table_sum {R:Type*} [Fintype R] (keys : List ℕ) (w : ℕ → List I) (f : R → ℕ → ℂ) :
    tablePolynomial keys w (fun k=>∑ r,f r k) = ∑r,tablePolynomial keys w (f r) := by
  classical
  have aux (s : Finset R) : tablePolynomial keys w (fun k=>∑ r∈s,f r k) = ∑r∈s,tablePolynomial keys w (f r) := by
    induction s using Finset.induction_on with
    | empty => simp [table_zero]
    | insert r s hr ih => simp only [Finset.sum_insert hr,table_add,ih]
  exact aux Finset.univ

theorem table_orbit_positive {H I R:Type*} [Fintype H] [DecidableEq H] [Fintype R]
    (O : I → Mat H) (herm : ∀ i,(O i).IsHermitian) (sq : ∀ i,O i * O i = 1)
    (n : ℕ) (keys : List ℕ) (fiber : ℕ → List (ℕ×ℕ))
    (w : ℕ → List ℕ) (letter : ℕ → I) (back : R → ℕ → I) (idx : R → ℕ → ℕ)
    (entry : ℕ×ℕ → ℂ) (coef : ℕ → ℂ)
    (complete : (keys.flatMap fiber).Perm (allPairs n))
    (grouped : ∀ k ∈ keys, ∀ p ∈ fiber k, CoeffKernel.reduced (w p.1) (w p.2) = w k)
    (values : ∀ k ∈ keys, coef k = ((fiber k).map entry).sum)
    (perm : ∀ r, (keys.map (idx r)).Perm keys)
    (inverse : ∀ r k, k∈keys → (w (idx r k)).map (back r)=(w k).map letter)
    (pos : (show Mat (Fin n) from fun i j => entry (i.val,j.val)).PosSemidef) :
    (evaluate O (tablePolynomial keys (fun k=>(w k).map letter) (fun k=>∑r,coef (idx r k)))).PosSemidef := by
  rw [table_sum,map_sum]
  apply psdSum; intro r
  rw [orbitTransfer O keys w (idx r) (back r) letter coef (perm r) (inverse r)]
  rw [tableGram O herm sq n keys fiber w (back r) entry coef complete grouped values]
  exact gramValue_pos _ _ pos

theorem table_outside (keys : List ℕ) (w : ℕ → List I) (c : ℕ → ℂ) (z : List I)
    (h : z ∉ keys.map w) : tablePolynomial keys w c z = 0 := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
    have h' : z≠w a ∧ z∉keys.map w := by simpa using h
    simp only [tablePolynomial,List.map_cons,List.sum_cons,Finsupp.add_apply]
    have u:=ih h'.2
    rw [Finsupp.single_eq_of_ne (Ne.symm h'.1), zero_add]
    exact u

theorem table_at_key (keys : List ℕ) (w : ℕ → List I) (c : ℕ → ℂ)
    (uniq : (keys.map w).Nodup) (k : ℕ) (hk : k ∈ keys) :
    tablePolynomial keys w c (w k) = c k := by
  induction keys with
  | nil => simp at hk
  | cons a keys ih =>
    obtain ⟨na,uq⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp hk with eq|hm
    · subst k
      simp only [tablePolynomial,List.map_cons,List.sum_cons,Finsupp.add_apply,Finsupp.single_eq_same]
      have q:=table_outside keys w c (w a) na
      simpa [tablePolynomial] using congrArg (fun x=>c a+x) q
    · have ne : w a ≠ w k := fun e=> na (e.symm ▸ List.mem_map_of_mem hm)
      simp only [tablePolynomial,List.map_cons,List.sum_cons,Finsupp.add_apply,Finsupp.single_eq_of_ne ne,zero_add]
      exact ih uq hm

#print axioms perm_from_packed
#print axioms tableGram
#print axioms table_orbit_positive
#print axioms table_at_key
#print axioms table_outside
end Recovery.FiberBridge
