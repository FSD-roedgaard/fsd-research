import Canonical
namespace C03FiveBridge
open C01 C02Compile HammingUpper Finset
open scoped BigOperators

def pack : (n : Nat) → (Fin n → F × F) → Cube (pairN n)
  | 0,_ => ()
  | n+1,z => (dec (z 0).1,dec (z 0).2,pack n (fun i => z i.succ))
def maskOf : (n : Nat) → (Fin n → Bool) → Cube n
  | 0,_ => ()
  | n+1,c => (c 0,maskOf n (fun i => c i.succ))
theorem mask_coord (n : Nat) (v : Cube n) : maskOf n (coord n v) = v := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,v⟩ := v; exact congrArg (Prod.mk b) (ih v)

theorem qpack (n : Nat) (c : Fin n → Bool) (z : Fin n → F × F) :
    enc (pairQ n (maskOf n c) (pack n z)) = ∑ i, enc (c i)*(z i).1*(z i).2 := by
  induction n with
  | zero => simp [pairQ,enc]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [maskOf,pack,pairQ,enc_xor,enc_and,enc_dec,ih]

theorem raw_affine (n : Nat) (g : Wire (Cube (pairN n))) (hg : Aff _ g) :
    ∃ (v : F) (u t : Fin n → F), ∀ z : Fin n → F×F,
      enc (g (pack n z)) = v + ∑ i, (u i*(z i).1+t i*(z i).2) := by
  induction n with
  | zero => exact ⟨enc (g ()),fun i => i.elim0,fun i => i.elim0,by simp [pack]⟩
  | succ n ih =>
    obtain ⟨a,h,⟨b,f,hf,repB⟩,repA⟩ := hg
    obtain ⟨v,u,t,h⟩ := ih f hf
    refine ⟨v,Fin.cases (enc a) u,Fin.cases (enc b) t,?_⟩
    intro z
    rw [Fin.sum_univ_succ]
    simp only [pack,repA,repB,enc_xor,enc_and,enc_dec,Fin.cases_zero,Fin.cases_succ,h]
    ring

theorem pop_count (n : Nat) (v : Cube n) :
    ∑ i, (if coord n v i then 1 else 0 : Nat) = active n v := by
  induction n with
  | zero => simp [active]
  | succ n ih =>
    obtain ⟨b,v⟩ := v
    rw [Fin.sum_univ_succ]
    simpa only [active,coord,Fin.cases_zero,Fin.cases_succ] using
      congrArg (fun x => (if b then 1 else 0) + x) (ih v)

theorem active_count (v : Cube 5) (a b : Flags) :
    countKind (fun i => kind (coord 5 v i) (a i) (b i)) 0 = active 5 v := by
  rw [←pop_count]
  unfold countKind
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  cases coord 5 v i <;> cases a i <;> cases b i <;> decide

#print axioms raw_affine
#print axioms qpack
end C03FiveBridge
