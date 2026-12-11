import ResidualBase
import HardCases
namespace C03Residual
open C01 C03FiveFormal C03DomainHelper

def addC : (n : Nat) → Cube n → Cube n → Cube n
 | 0,_,_ => ()
 | n+1,a,b => (a.1 ^^ b.1,addC n a.2 b.2)

theorem add_eval : ∀ n (a b : Cube (n+1)) z,
    ae n (addC (n+1) a b) z = (ae n a z ^^ ae n b z) := by
  intro n
  induction n with
  | zero => intro a b z; rfl
  | succ n ih =>
    intro a b z
    change (((a.1 ^^ b.1) && z.testBit 0) ^^ ae n (addC (n+1) a.2 b.2) (z/2)) =
      (((a.1 && z.testBit 0) ^^ ae n a.2 (z/2)) ^^ ((b.1 && z.testBit 0) ^^ ae n b.2 (z/2)))
    rw [ih]
    cases a.1 <;> cases b.1 <;> cases z.testBit 0 <;>
      cases ae n a.2 (z/2) <;> cases ae n b.2 (z/2) <;> decide

theorem target_add (u v z : Nat) : target (u ^^^ v) z = (target u z ^^ target v z) := by
  let f := fun (c : Nat) (acc : Bool) (i : Nat) => acc ^^ (c.testBit i && z.testBit i && z.testBit (i+5))
  have aux (L : List Nat) (p q : Bool) :
      L.foldl (f (u ^^^ v)) (p ^^ q) = (L.foldl (f u) p ^^ L.foldl (f v) q) := by
    induction L generalizing p q with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      simp only [f,Nat.testBit_xor]
      cases p <;> cases q <;> cases u.testBit i <;> cases v.testBit i <;>
        cases z.testBit i <;> cases z.testBit (i+5) <;> decide
  exact aux _ false false

def Valid {w s e} (h : Dom w s e → Bool) (q : Nat) (a b r : Cube 11) : Prop :=
  ∀ z, (h z ^^ target q z) = (ae 10 r z ^^ (ae 10 a z && ae 10 b z))

theorem extract {w s e} (q : Nat) (h : Dom w s e → Bool)
    (hard : HardOne (@project w s e) (query q))
    (run : Can (withCache (RawOn (@project w s e)) [h]) 1 (query q)) :
    ∃ a b r, Valid h q a b r := by
  obtain ⟨u,v,t,hu,hv,ht,H⟩ := one_helper_raw_residual (@project w s e) h (query q) hard run
  obtain ⟨a,ea⟩ := reify hu
  obtain ⟨b,eb⟩ := reify hv
  obtain ⟨r,er⟩ := reify ht
  refine ⟨a,b,r,?_⟩
  intro z
  simpa only [project,C03FiveFormal.query,ea,eb,er] using H z

theorem subtract {w s e} {h : Dom w s e → Bool} {p q a b r c d t}
    (one : Valid h p a b r) (two : Valid h q c d t) :
    TwoRaw w s e (p ^^^ q) a b c d (addC 11 r t) := by
  intro z
  rw [target_add,add_eval]
  have aux : ∀ hh x y k l i j : Bool, (hh ^^ x) = (k ^^ i) → (hh ^^ y) = (l ^^ j) →
      (x ^^ y) = ((i ^^ j) ^^ (k ^^ l)) := by decide
  exact aux _ _ _ _ _ _ _ (one z) (two z)


end C03Residual
