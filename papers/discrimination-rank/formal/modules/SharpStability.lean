import ProjectiveStability

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery

abbrev ScalarRecord := Fin 1
def oneMass (t:ℝ) : Mat ScalarRecord := scale t 1

theorem onePair (a b:ℝ) : ev (oneMass a) (oneMass b)=a*b := by
  simp [oneMass,scale,ev,Matrix.smul_mul,Matrix.mul_smul,one_mul,trace_smul,mul_comm]

theorem unitMass (t:ℝ) : mass (oneMass t)=t := by
  simp [oneMass,scale,ev,mass,Matrix.mul_smul,trace_smul]

def tiedStates (e:ℝ) (x:Fin 2) : Mat ScalarRecord :=
  oneMass (if x=0 then 1-e else e)

def splitGuess (t:ℝ) (lo:0≤t) (hi:t≤1) : POVM (Fin 2) ScalarRecord where
  effect:=tiedStates t
  psd x:=scale_pos Matrix.PosSemidef.one (by split <;> linarith)
  complete:=by
    simp [tiedStates,oneMass,scale,Fin.sum_univ_two,Complex.ofReal_sub,sub_smul]

theorem tiedPhysical (e:ℝ) (lo:0≤e) (hi:e≤1) : physical (tiedStates e) := by
  refine ⟨(splitGuess e lo hi).psd,?_⟩;simp [tiedStates,Fin.sum_univ_two,unitMass]

theorem tiedScore (e t:ℝ) (lo:0≤t) (hi:t≤1) :
    score (tiedStates e) (splitGuess t lo hi)=(1-t)*(1-e)+t*e := by
  simp [score,splitGuess,tiedStates,Fin.sum_univ_two,onePair]

theorem tiedOptimal (e:ℝ) (_lo:0≤e) (hi:e≤1/2) (N:POVM (Fin 2) ScalarRecord) :
    score (tiedStates e) N≤1-e := by
  have h : cert (tiedStates e) (oneMass (1-e)) (1-e) := by
    refine ⟨?_,unitMass _⟩;intro x;by_cases hx:x=0
    · simp [tiedStates,hx,Matrix.PosSemidef.zero]
    · simp only [tiedStates,hx,if_false,oneMass,scale,←sub_smul,←Complex.ofReal_sub]
      exact scale_pos Matrix.PosSemidef.one (by linarith)
  exact measurementBound _ _ _ h N

theorem tiedSharp (e:ℝ) (lo:0≤e) (hi:e≤1/2) :
    physical (tiedStates e) ∧ (∑x,tiedStates e x)=1 ∧
    (∀ N:POVM (Fin 2) ScalarRecord,score (tiedStates e) N≤1-e) ∧
    score (tiedStates e) (splitGuess 0 (by norm_num) (by norm_num))=1-e ∧
    ∀ (t:ℝ) (a:0≤t) (b:t≤1),
      (1-e)-score (tiedStates e) (splitGuess t a b)=t*(1-2*e) := by
  have el:e≤1:=by linarith
  refine ⟨tiedPhysical e lo el,(splitGuess e lo el).complete,tiedOptimal e lo hi,?_,?_⟩
  · rw [tiedScore];ring
  · intro t a b;rw [tiedScore];ring

theorem halfNonprojective :
    (∀ N:POVM (Fin 2) ScalarRecord,score (tiedStates (1/2)) N≤
       score (tiedStates (1/2)) (splitGuess (1/2) (by norm_num) (by norm_num))) ∧
    (tiedStates (1/2) 0)*(tiedStates (1/2) 0)≠tiedStates (1/2) 0 := by
  constructor
  · intro N;rw [tiedScore]
    linarith only [tiedOptimal (1/2) (by norm_num) (by norm_num) N]
  · intro he
    have h:=congrArg (fun A:Mat ScalarRecord => (A 0 0).re) he
    norm_num [tiedStates,oneMass,scale,Matrix.mul_apply,Fin.sum_univ_one,Matrix.smul_apply] at h

#print axioms tiedSharp
#print axioms halfNonprojective
end Recovery
