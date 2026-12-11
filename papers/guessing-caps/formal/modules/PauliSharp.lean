import Tradeoff
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

noncomputable section
set_option linter.unnecessarySeqFocus false
open Matrix
open scoped ComplexOrder
namespace FiniteRecords
abbrev M2 := Mat (Fin 2)

 
def bloch (u v : ℝ) : M2 :=
  !![((1+v)/8 : ℝ), (u/8 : ℝ); (u/8 : ℝ), ((1-v)/8 : ℝ)]

def px : M2 := !![0,1;1,0]
def pz : M2 := !![1,0;0,-1]

private theorem scalePSD {M : M2} (h : M.PosSemidef) (c : ℝ) (hc : 0≤c) :
    ((c:ℂ) • M).PosSemidef := by
  rw [← spectralRep h.1, ← rep_scale]
  exact (rep_pos_iff _ _).mpr (fun i => mul_nonneg hc (h.eigenvalues_nonneg i))

theorem blochGram (u v : ℝ) (h : u^2+v^2=1) :
    bloch u v = (4:ℂ) • ((bloch u v)ᴴ * bloch u v) := by
  have hc : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bloch, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, smul_eq_mul, map_ofNat] <;>
    first | (ring_nf; done) | linear_combination (norm := ring) (-(1:ℂ)/16) * hc

theorem blochPos (u v : ℝ) (h : u^2+v^2=1) : (bloch u v).PosSemidef := by
  rw [blochGram u v h]
  exact scalePSD (Matrix.posSemidef_conjTranspose_mul_self _) 4 (by norm_num)

theorem blochCap (u v : ℝ) (h : u^2+v^2=1) :
    (((1/4:ℂ) • (1:M2))-bloch u v).PosSemidef := by
  have eq : (1/4:ℂ) • (1:M2)-bloch u v = bloch (-u) (-v) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bloch,Matrix.one_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_add,
        Complex.ofReal_sub] <;> ring
  rw [eq]
  exact blochPos _ _ (by nlinarith)

theorem blochTrace (u v : ℝ) : ev 1 (bloch u v) = 1/4 := by
  simp [ev,Matrix.trace,Fin.sum_univ_two,bloch, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub] <;> ring

theorem blochX (u v : ℝ) : ev px (bloch u v) = u/4 := by
  simp [ev,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,px,bloch] <;> ring

theorem blochZ (u v : ℝ) : ev pz (bloch u v) = v/4 := by
  simp [ev,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pz,bloch] <;> ring

theorem ev_comm {n : Type*} [Fintype n] (M R : Mat n) : ev M R = ev R M := by
  simp only [ev, Matrix.trace_mul_comm M R]

theorem capBound (u v : ℝ) (h : u^2+v^2=1) (Q : FourPOVM (Fin 2)) :
    guess Q (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v) ≤ 1/2 := by
  have one (a b : ℝ) (hab : a^2+b^2=1) (M : M2) (hm : M.PosSemidef) :
      ev M (bloch a b) ≤ (1/4:ℝ)*ev M 1 := by
    have le := ev_le_of_dom (blochCap a b hab) hm
    rw [ev_comm M _,ev_comm M 1]
    convert le using 1
    simpa using (ev_scale (1/4:ℝ) (1:M2) M).symm
  have total := congrArg (fun M : M2 => ev M 1) Q.total
  dsimp only at total
  simp only [ev_add] at total
  have tr : ev (1:M2) 1=2 := by norm_num [ev,Matrix.trace,Fin.sum_univ_two]
  rw [tr] at total
  unfold guess
  linarith [one u v h _ Q.p1, one (-u) (-v) (by nlinarith) _ Q.p2,
    one u (-v) (by nlinarith) _ Q.p3, one (-u) v (by nlinarith) _ Q.p4]

theorem blochSelf (u v : ℝ) (h : u^2+v^2=1) : ev (bloch u v) (bloch u v) = 1/16 := by
  have he := congrArg (fun M : M2 => (trace M).re) (blochGram u v h)
  dsimp only at he
  rw [(blochPos u v h).1.eq,trace_smul] at he
  have ht := blochTrace u v
  simp only [ev,one_mul,smul_eq_mul,Complex.mul_re] at he ht ⊢
  norm_num at he
  linarith

def qubitPOVM (u v : ℝ) (h : u^2+v^2=1) : FourPOVM (Fin 2) where
  pp := (2:ℂ) • bloch u v
  mm := (2:ℂ) • bloch (-u) (-v)
  pm := (2:ℂ) • bloch u (-v)
  mp := (2:ℂ) • bloch (-u) v
  p1 := scalePSD (blochPos _ _ h) 2 (by norm_num)
  p2 := scalePSD (blochPos _ _ (by nlinarith)) 2 (by norm_num)
  p3 := scalePSD (blochPos _ _ (by nlinarith)) 2 (by norm_num)
  p4 := scalePSD (blochPos _ _ (by nlinarith)) 2 (by norm_num)
  total := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bloch,Matrix.one_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_add,
        Complex.ofReal_sub] <;> ring

theorem qubitPOVM_success (u v : ℝ) (h : u^2+v^2=1) :
    guess (qubitPOVM u v h) (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v) = 1/2 := by
  have one (x y : ℝ) (hxy : x^2+y^2=1) : ev ((2:ℂ) • bloch x y) (bloch x y) = 1/8 := by
    have he := ev_scale 2 (bloch x y) (bloch x y)
    norm_num [blochSelf x y hxy] at he
    linarith
  change ev _ _ + ev _ _ + ev _ _ + ev _ _ = _
  simp only [qubitPOVM, one u v h, one (-u) (-v) (by nlinarith), one u (-v) (by nlinarith),
    one (-u) v (by nlinarith)]
  norm_num

theorem pauliEffects :
    ((1:M2)-px).PosSemidef ∧ ((1:M2)+px).PosSemidef ∧
    ((1:M2)-pz).PosSemidef ∧ ((1:M2)+pz).PosSemidef := by
  have four (s t : ℝ) (h : s^2+t^2=1) : ((8:ℂ) • bloch s t).PosSemidef :=
    scalePSD (blochPos s t h) 8 (by norm_num)
  have h1 : (1:M2)-px = (8:ℂ) • bloch (-1) 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [px,bloch,Matrix.one_apply,smul_eq_mul]
  have h2 : (1:M2)+px = (8:ℂ) • bloch 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [px,bloch,Matrix.one_apply,smul_eq_mul]
  have h3 : (1:M2)-pz = (8:ℂ) • bloch 0 (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [pz,bloch,Matrix.one_apply,smul_eq_mul]
  have h4 : (1:M2)+pz = (8:ℂ) • bloch 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [pz,bloch,Matrix.one_apply,smul_eq_mul]
  rw [h1,h2,h3,h4]
  exact ⟨four _ _ (by norm_num),four _ _ (by norm_num),four _ _ (by norm_num),four _ _ (by norm_num)⟩

theorem qubitBias (u v : ℝ) :
    ev px (dFirst (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v)) = u ∧
    ev pz (dSecond (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v)) = v := by
  simp only [dFirst,dSecond,ev_sub_right,ev_add_right,blochX,blochZ]
  constructor <;> ring

#print axioms capBound
#print axioms qubitPOVM_success
#print axioms pauliEffects
#print axioms qubitBias
end FiniteRecords
