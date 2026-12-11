import CompileUpper
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Pi

namespace C03FiveBridge
open Finset C01 C02Compile HammingUpper
open scoped BigOperators

abbrev I := Fin 5
abbrev P := I → F × F
abbrev Flags := I → Bool

def kind (d a b : Bool) : Fin 3 := if d then 0 else if a || b then 1 else 2
def canonical (w s : Nat) (i : I) : Fin 3 :=
  if i.val < w then 0 else if i.val < w+s then 1 else 2

def countKind (f : I → Fin 3) (j : Fin 3) := (univ.filter (fun i => f i=j)).card

theorem total_counts (f : I → Fin 3) : countKind f 0 + countKind f 1 + countKind f 2 = 5 := by
  have h := Finset.card_eq_sum_card_fiberwise (s:=(univ : Finset I)) (t:=(univ : Finset (Fin 3)))
    (f:=f) (fun i _ => mem_univ (f i))
  simpa [countKind,Fin.sum_univ_succ,add_assoc] using h.symm

theorem canonical_counts (w s : Fin 6) (h : w.val + s.val ≤ 5) :
    countKind (canonical w.val s.val) 0 = w.val ∧
    countKind (canonical w.val s.val) 1 = s.val ∧
    countKind (canonical w.val s.val) 2 = 5-(w.val+s.val) := by
  revert h; fin_cases w <;> fin_cases s <;> decide

theorem ordered (f : I → Fin 3) :
    ∃ e : I ≃ I, ∀ i, f (e i) = canonical (countKind f 0) (countKind f 1) i := by
  classical
  let w := countKind f 0
  let s := countKind f 1
  have h := total_counts f
  change w+s+countKind f 2=5 at h
  let c := canonical w s
  have counts := canonical_counts (⟨w,by omega⟩ : Fin 6) (⟨s,by omega⟩ : Fin 6) (by change w+s ≤ 5; omega)
  have card (j : Fin 3) : Fintype.card {i // c i = j} = Fintype.card {i // f i = j} := by
    simp only [Fintype.card_subtype]
    change countKind c j = countKind f j
    fin_cases j
    · exact counts.1
    · exact counts.2.1
    · change countKind c 2 = countKind f 2
      have hc : countKind c 2 = 5-(w+s) := counts.2.2
      omega
  let g (j : Fin 3) : {i // c i = j} ≃ {i // f i = j} := Fintype.equivOfCardEq (card j)
  let e := (Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨e,fun i => (g (c i) ⟨i,rfl⟩).property⟩

/-- Involution on a raw pair: translate on active pairs, interchange or shear
    on inactive ones. All coordinates are binary. -/
def localMap (d a b : Bool) (v : F × F) : F × F :=
  if d then (v.1+enc b,v.2+enc a)
  else if b then (if a then v.1+v.2 else v.2, if a then v.2 else v.1) else v
def cx (d a : Bool) : F := if d then enc a else 0
def cy (d a b : Bool) : F := if d then enc b else enc (a && b)
def off (d a b : Bool) : F := if d then enc a * enc b else 0

theorem local_involution : ∀ d a b : Bool, ∀ x y : F,
    localMap d a b (localMap d a b (x,y)) = (x,y) := by decide
theorem local_product : ∀ d a b : Bool, ∀ x y : F,
    (localMap d a b (x,y)).1 * (localMap d a b (x,y)).2 =
     x*y + (off d a b + cx d a * x + cy d a b * y) := by decide

def normalTerm (j : Fin 3) (x y : F) := if j=0 then x*y else if j=1 then x else 0
theorem local_level : ∀ d a b : Bool, ∀ x y : F,
    let z := localMap d a b (x,y)
    enc d*z.1*z.2 + enc a*z.1 + enc b*z.2 =
      normalTerm (kind d a b) x y + off d a b := by decide

def query (c : Flags) (z : P) : F := ∑ i, enc (c i)*(z i).1*(z i).2
def level (d a b : Flags) (z : P) : F :=
  ∑ i, (enc (d i)*(z i).1*(z i).2 + enc (a i)*(z i).1 + enc (b i)*(z i).2)
def normal (w s : Nat) (z : P) : F := ∑ i, normalTerm (canonical w s i) (z i).1 (z i).2
def transform (d a b : Flags) (e : I ≃ I) (z : P) (i : I) :=
  localMap (d i) (a i) (b i) (z (e.symm i))

def affine (f : P → F) : Prop := ∃ (v : F) (u t : I → F), ∀ z,
  f z = v + ∑ i, (u i*(z i).1 + t i*(z i).2)

theorem canonicalize (d a b : Flags) :
    let f := fun i => kind (d i) (a i) (b i)
    let w := countKind f 0
    let s := countKind f 1
    ∃ (e : I ≃ I) (v : F),
      Function.Bijective (transform d a b e) ∧
      (∀ z, level d a b (transform d a b e z) = normal w s z + v) ∧
      (∀ c : Flags, ∃ g : P → F, affine g ∧ ∀ z,
        query c (transform d a b e z) = query (fun i => c (e i)) z + g z) := by
  classical
  let f := fun i => kind (d i) (a i) (b i)
  let w := countKind f 0
  let s := countKind f 1
  obtain ⟨e,he⟩ := ordered f
  let v := ∑ i, off (d (e i)) (a (e i)) (b (e i))
  refine ⟨e,v,?_ ,?_,?_⟩
  · let inv (z : P) (i : I) := localMap (d (e i)) (a (e i)) (b (e i)) (z (e i))
    have invL : Function.LeftInverse inv (transform d a b e) := by
      intro z; funext i
      simp only [inv,transform,e.symm_apply_apply]
      exact local_involution _ _ _ _ _
    have invR : Function.RightInverse inv (transform d a b e) := by
      intro z; funext i
      simp only [inv,transform,e.apply_symm_apply]
      exact local_involution _ _ _ _ _
    exact ⟨invL.injective,invR.surjective⟩
  · intro z
    unfold level
    rw [← e.sum_comp (fun i => enc (d i)*(transform d a b e z i).1*(transform d a b e z i).2 +
      enc (a i)*(transform d a b e z i).1 + enc (b i)*(transform d a b e z i).2)]
    unfold normal
    dsimp only [v]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [transform,e.symm_apply_apply,←he i,f] using
      local_level (d (e i)) (a (e i)) (b (e i)) (z i).1 (z i).2
  · intro c
    let u (i : I) := enc (c (e i)) * cx (d (e i)) (a (e i))
    let t (i : I) := enc (c (e i)) * cy (d (e i)) (a (e i)) (b (e i))
    let a0 (i : I) := enc (c (e i)) * off (d (e i)) (a (e i)) (b (e i))
    let g (z : P) := (∑ i, a0 i) + ∑ i, (u i*(z i).1+t i*(z i).2)
    refine ⟨g,⟨_,u,t,fun _ => rfl⟩,?_⟩
    intro z
    unfold query
    rw [← e.sum_comp (fun i => enc (c i)*(transform d a b e z i).1*(transform d a b e z i).2)]
    dsimp only [g]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    simp only [transform,e.symm_apply_apply]
    rw [show z i = ((z i).1,(z i).2) from rfl,local_product]
    dsimp only [u,t,a0]
    ring

/-- Pullback of every raw affine gate operand is again affine. -/
theorem affine_transform (d a b : Flags) (e : I ≃ I) (h : P → F) (hh : affine h) :
    affine (fun z => h (transform d a b e z)) := by
  classical
  obtain ⟨v,u,t,r⟩ := hh
  let s (i : I) (x y : F) := u (e i) * (localMap (d (e i)) (a (e i)) (b (e i)) (x,y)).1 +
    t (e i) * (localMap (d (e i)) (a (e i)) (b (e i)) (x,y)).2
  have loc : ∀ d a b : Bool, ∀ u t x y : F,
    let f := fun x y : F => u*(localMap d a b (x,y)).1+t*(localMap d a b (x,y)).2
    f x y = f 0 0 + ((f 1 0 - f 0 0)*x + (f 0 1-f 0 0)*y) := by decide
  refine ⟨v+∑ i,s i 0 0,fun i => s i 1 0 - s i 0 0,fun i => s i 0 1 - s i 0 0,?_⟩
  intro z
  change h (transform d a b e z) = _
  rw [r,add_assoc,← Finset.sum_add_distrib]
  congr 1
  rw [← e.sum_comp (fun i => u i*(transform d a b e z i).1+t i*(transform d a b e z i).2)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [transform,e.symm_apply_apply,s] using loc (d (e i)) (a (e i)) (b (e i))
    (u (e i)) (t (e i)) (z i).1 (z i).2

#print axioms affine_transform
#print axioms canonicalize
end C03FiveBridge
