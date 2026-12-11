import CoefficientChecks
import SignedCertificate
import Mathlib.Data.List.Count
namespace Recovery.CoeffKernel
open Recovery.Quadratic

theorem zsum_value (d:ℕ) (v:List α) (f:α→ZPair) :
    value d (zsum f v)=(v.map (fun a=>value d (f a))).sum := by
  have gen (u:List α) (x:ZPair) :
      value d (u.foldl (fun t a=>plus t (f a)) x)=value d x+(u.map (fun a=>value d (f a))).sum := by
    induction u generalizing x with
    | nil => simp
    | cons a u ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,value_plus];ring
  simpa [zsum,value] using gen v (0,0)

theorem inner_value (d:ℕ) (g:Rows) (i:ℕ) (col:Sparse) :
    value d (inner d g i col)=(col.map (fun a=>value d (ge g i a.1)*value d a.2)).sum := by
  simp only [inner,zsum_value,value_times]

theorem outer_value (d:ℕ) (v:Array ZPair) (col:Sparse) :
    value d (outer d v col)=(col.map (fun a=>value d v[a.1]!*value d a.2)).sum := by
  simp only [outer,zsum_value,value_times]

theorem basic_value (d:ℕ) (h:Rows) (fiber:List (ℕ×ℕ)) :
    value d (basic h fiber)=(fiber.map (fun a=>value d (h[a.1]!)[a.2]!)).sum :=
  zsum_value _ _ _

theorem integer_scale (d:ℕ) (a:ℤ) (p:ZPair) :
    value d (timesInt a p)=(a:ℝ)*value d p := by simp [timesInt,value];ring

theorem checked_word_values (d:ℕ) (endLine:Bool) (den:ℤ) (w:List ℕ) (p:List ℕ) (f q:Array ZPair)
    (h:checkWord endLine den w p f q=true) :
    let A:ℝ:=(p.map (fun i=>value d f[i]!)).sum
    let B:ℝ:=(p.map (fun i=>value d q[i]!)).sum
    ((if endLine then 6 else 12):ℝ)*(A-B)=(6*den:ℤ)*value d (target endLine w.length) ∧
    (balance w:ℝ)*A = if w=[] then (6*den:ℤ) else 0 := by
  dsimp only
  unfold checkWord at h
  rw [decide_eq_true_eq] at h
  obtain ⟨a,b⟩:=h
  have x:=congrArg (value d) a
  have y:=congrArg (value d) b
  simp only [integer_scale,value_plus,value_neg,zsum_value] at x y
  constructor
  · cases endLine <;> simpa using x
  · by_cases hw:w=[] <;> simpa [hw,value] using y

theorem member_oddSet {r:ℕ} (w:List (Fin r)) (i:Fin r) :
    i∈oddSet w ↔ w.count i % 2=1 := by
  induction w with
  | nil => simp [oddSet]
  | cons j w ih =>
    by_cases eq:j=i
    · subst j;by_cases h:i∈oddSet w
      · have q:=ih.mp h;simp [oddSet,h,List.count_cons];omega
      · have q:=mt ih.mpr h;simp [oddSet,h,List.count_cons];omega
    · have ne:=Ne.symm eq
      by_cases h:j∈oddSet w <;> simp [oddSet,h,eq,ne,List.count_cons,ih]

theorem balance_correct (w:List (Fin 3)) :
    balance (w.map Fin.val) = if oddSet w=∅ then 8 else 0 := by
  let a:=w.map Fin.val
  have h0:a.count 0=w.count (0:Fin 3):=by simpa [a] using List.count_map_of_injective w Fin.val Fin.val_injective (0:Fin 3)
  have h1:a.count 1=w.count (1:Fin 3):=by simpa [a] using List.count_map_of_injective w Fin.val Fin.val_injective (1:Fin 3)
  have h2:a.count 2=w.count (2:Fin 3):=by simpa [a] using List.count_map_of_injective w Fin.val Fin.val_injective (2:Fin 3)
  change balance a=_
  simp only [balance,h0,h1,h2]
  have zz:(w.count 0%2=0 ∧ w.count 1%2=0 ∧ w.count 2%2=0) ↔ oddSet w=∅ := by
    constructor
    · rintro ⟨a,b,c⟩;ext i
      have hz: w.count i%2=0 := by
        fin_cases i
        · exact a
        · exact b
        · exact c
      simp [member_oddSet,hz]
    · intro z
      have h (i:Fin 3):w.count i%2=0:=by
        have no:i∉oddSet w:=by simp [z]
        rw [member_oddSet] at no;omega
      exact ⟨h 0,h 1,h 2⟩
  simp only [zz]

#print axioms checked_word_values
#print axioms balance_correct
end Recovery.CoeffKernel
