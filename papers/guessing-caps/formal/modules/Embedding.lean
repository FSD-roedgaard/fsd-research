import SharpError

 
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords
private theorem scalarDiff (u v : ℝ) :
    dFirst (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v) =
      ((2*u:ℝ):ℂ) • (bloch 1 0 - bloch (-1) 0) ∧
    dSecond (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v) =
      ((2*v:ℝ):ℂ) • (bloch 0 1 - bloch 0 (-1)) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bloch,dFirst,dSecond,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_sub] <;> norm_num <;> ring

private theorem ev_scale_right (c : ℝ) (M N : M2) : ev M ((c:ℂ) • N) = c*ev M N := by
  rw [ev_comm M _,ev_scale,ev_comm N M]

theorem optimalQubitBits (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (O T : M2)
    (o1 : ((1:M2)-O).PosSemidef) (o2 : ((1:M2)+O).PosSemidef)
    (t1 : ((1:M2)-T).PosSemidef) (t2 : ((1:M2)+T).PosSemidef) :
    ev O (dFirst (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v)) ≤ u ∧
    ev T (dSecond (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v)) ≤ v := by
  obtain ⟨hx,hz⟩ := scalarDiff u v
  rw [hx,hz,ev_scale_right,ev_scale_right,ev_sub_right,ev_sub_right]
  have p1 := ev_nonneg o1 (blochPos 1 0 (by norm_num))
  have p2 := ev_nonneg o2 (blochPos (-1) 0 (by norm_num))
  have p3 := ev_nonneg t1 (blochPos 0 1 (by norm_num))
  have p4 := ev_nonneg t2 (blochPos 0 (-1) (by norm_num))
  simp only [ev_sub,ev_add,blochTrace] at p1 p2 p3 p4
  have a : ev O (bloch 1 0)-ev O (bloch (-1) 0) ≤ 1/2 := by linarith
  have c : ev T (bloch 0 1)-ev T (bloch 0 (-1)) ≤ 1/2 := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a hu]
  · linarith only [mul_le_mul_of_nonneg_left c hv]

def flaggedGuess {Z : Type*} [Fintype Z] (prior : Z → ℝ)
    (D : Z → FourPOVM (Fin 2)) (u v : ℝ) :=
  ∑ z, prior z * guess (D z) (bloch u v) (bloch (-u) (-v)) (bloch u (-v)) (bloch (-u) v)

 
theorem embeddedObstruction {Z : Type*} [Fintype Z] (prior : Z → ℝ)
    (hp : ∀ z, 0≤prior z) (mass : ∑ z, prior z=1)
    (w v r : ℝ) (hw : 0≤w) (hv : 0≤v) (hr : 0<r) (hr2 : r^2=w^2+v^2) :
    (∀ D : Z → FourPOVM (Fin 2), flaggedGuess prior D (w/r) (v/r) ≤ 1/2) ∧
    (∃ D : Z → FourPOVM (Fin 2), flaggedGuess prior D (w/r) (v/r) = 1/2) ∧
    (∀ (O T : Z → M2),
      (∀ z, ((1:M2)-O z).PosSemidef ∧ ((1:M2)+O z).PosSemidef ∧
        ((1:M2)-T z).PosSemidef ∧ ((1:M2)+T z).PosSemidef) →
      let pp := bloch (w/r) (v/r)
      let mm := bloch (-(w/r)) (-(v/r))
      let pm := bloch (w/r) (-(v/r))
      let mp := bloch (-(w/r)) (v/r)
      (∑ z, prior z * ev (O z) (dFirst pp mm pm mp)) ≤ w/r ∧
      (∑ z, prior z * ev (T z) (dSecond pp mm pm mp)) ≤ v/r) ∧
    w*((1-w/r)/2)+v*((1-v/r)/2)=(w+v-r)/2 := by
  have h : (w/r)^2+(v/r)^2=1 := by field_simp; nlinarith
  have avg {f : Z → ℝ} {c : ℝ} (bound : ∀ z,f z ≤ c) :
      ∑ z,prior z * f z ≤ c := calc
    _ ≤ ∑ z,prior z*c := Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (bound z) (hp z))
    _ = c := by rw [← Finset.sum_mul,mass,one_mul]
  refine ⟨fun D => avg (fun z => capBound _ _ h (D z)),?_,?_,?_⟩
  · refine ⟨fun _ => qubitPOVM _ _ h,?_⟩
    simp only [flaggedGuess,qubitPOVM_success,← Finset.sum_mul,mass,one_mul]
  · intro O T valid
    dsimp only
    have le (z : Z) := optimalQubitBits (w/r) (v/r) (div_nonneg hw hr.le) (div_nonneg hv hr.le)
      (O z) (T z) (valid z).1 (valid z).2.1 (valid z).2.2.1 (valid z).2.2.2
    exact ⟨avg (fun z => (le z).1),avg (fun z => (le z).2)⟩
  · field_simp
    nlinarith

 
theorem embeddedLower (w v r K : ℝ) (hpos : 0<w+v-r)
    (bound : 1/2≤K*((w+v-r)/2)) : 1/(w+v-r) ≤ K := by
  rw [div_le_iff₀ hpos]
  linarith

#print axioms optimalQubitBits
#print axioms embeddedObstruction
#print axioms embeddedLower
end FiniteRecords
