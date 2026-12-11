import TableConclusion
import CoefficientBridge

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery.FiberBridge
open Recovery Recovery.CoeffKernel Recovery.Quadratic

def normCoef (d:ℕ) (den:ℤ) (orb:List ℕ) (c:Array ZPair) : ℂ :=
  (((orb.map (fun i=>value d c[i]!)).sum/(6*(den:ℝ))):ℝ)

def scaledTarget (d:ℕ) (e:Bool) (n:ℕ) : ℝ := value d (target e n)/(if e then 6 else 12)

theorem targetAtLength (r d:ℕ) (e:Bool) (w:List (Fin r)) :
    (Finsupp.single [] (scaledTarget d e 0:ℂ)+
      ∑i,Finsupp.single [i] (scaledTarget d e 1:ℂ):Polynomial (Fin r)) w=
      (scaledTarget d e w.length:ℂ) := by
  classical
  rcases w with _|⟨i,w⟩
  · simp [Finsupp.finset_sum_apply,Finsupp.single_apply]
  · rcases w with _|⟨j,w⟩
    · simp [Finsupp.finset_sum_apply,Finsupp.single_apply]
    · simp [Finsupp.finset_sum_apply,Finsupp.single_apply,scaledTarget,target,value]

theorem fieldMatch (d:ℕ) (e:Bool) (den:ℤ) (hd:0<den) (w:List (Fin 3))
    (orb:List ℕ) (f q:Array ZPair) (hc: checkWord e den (w.map Fin.val) orb f q=true) :
    normCoef d den orb f - normCoef d den orb q =
      (Finsupp.single [] (scaledTarget d e 0:ℂ)+
      ∑i,Finsupp.single [i] (scaledTarget d e 1:ℂ):Polynomial (Fin 3)) w ∧
    (oddSet w=∅ → (Fintype.card (Word 3):ℂ)*normCoef d den orb f=
      (Finsupp.single [] 1:Polynomial (Fin 3)) w) := by
  obtain ⟨a,b⟩:=checked_word_values d e den (w.map Fin.val) orb f q hc
  simp only [List.length_map,Int.cast_mul,Int.cast_ofNat] at a b
  have hh:(den:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hd)
  constructor
  · rw [targetAtLength]
    unfold normCoef scaledTarget
    rw [←Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    cases e <;> simp only [Bool.false_eq_true,↓reduceIte] at a ⊢ <;> field_simp <;> linarith
  · intro he
    rw [balance_correct,if_pos he] at b
    have cards:Fintype.card (Word 3)=8:=by simp [Word,Fintype.card_fun]
    rw [cards]
    by_cases emp:w=[]
    · subst w
      simp [normCoef,Finsupp.single_apply] at b ⊢
      have t : (8:ℝ)*((orb.map (fun i=>value d f[i]!)).sum/(6*(den:ℝ)))=1 := by field_simp;linarith
      simpa using congrArg Complex.ofReal t
    · have n:w.map Fin.val≠[]:=by simpa using emp
      simp [n] at b
      rw [Finsupp.single_eq_of_ne (Ne.symm emp)]
      have zz : (orb.map (fun i=>value d f[i]!)).sum=0:=by linarith
      simp [normCoef,zz]

#print axioms targetAtLength
#print axioms fieldMatch
end Recovery.FiberBridge
