import WalshPOVM
import CliffordCompression
import Mathlib.Tactic.NoncommRing

noncomputable section
open Matrix FiniteRecords
open scoped ComplexOrder
namespace WordDecisions
set_option linter.unusedSectionVars false
variable {X I H : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

theorem plusObsPSD {G : Mat H} (hr : G.IsHermitian) (hs : G*G=1) : (1+G).PosSemidef := by
  have h := squarePSD (Matrix.isHermitian_one.add hr)
  have h2 : ((1:Mat H)+G)*(1+G)=(1+G)+(1+G) := by noncomm_ring [hs]
  rw [h2] at h
  have h3 := scale_pos h (by norm_num : (0:ℝ) ≤ 1/2)
  have eq : scale (1/2:ℝ) ((1+G)+(1+G))=1+G := by
    unfold scale
    rw [←two_smul ℂ (1+G),smul_smul]
    norm_num
  rwa [eq] at h3

theorem invObs {G : Mat H} (hr : G.IsHermitian) (hs : G*G=1) : observable G := by
  exact ⟨by simpa [sub_eq_add_neg] using plusObsPSD hr.neg (by simpa : (-G)*(-G)=1),
     plusObsPSD hr hs⟩

theorem traceInvUB {O G : Mat H} (hO : observable O) (hG : observable G) :
    ev O G ≤ mass (1:Mat H) := by
  have h := ev_nonneg hO.1 hG.2
  have k := ev_nonneg hO.2 hG.1
  simp only [ev_sub,ev_sub_right,ev_add,ev_add_right] at h k
  unfold mass
  linarith

 
theorem exactSphere (s : I → X → ℝ) (t : I → ℝ) (G : I → Mat H)
    (bal : ∀ i, ∑ x, s i x = 0)
    (sgn : ∀ i x, (s i x)^2=1)
    (orth : ∀ i j, ∑ x, s i x*s j x = if i=j then (Fintype.card X : ℝ) else 0)
    (ht : ∀ i,0≤t i) (hnorm : ∑ i,t i^2=1)
    (herm : ∀ i,(G i).IsHermitian) (square : ∀ i,G i*G i=1)
    (anti : ∀ i j,i≠j → G i*G j+G j*G i=0) (htr : ∀ i,mass (G i)=0)
    (hn : 0<(Fintype.card X : ℝ)) (hd : 0<mass (1:Mat H)) :
    ∃ A : X → Mat H, physical A ∧ reaches s A t ∧
    (∃ P : POVM X H, (∑ x, ev (P.effect x) (A x))=2/(Fintype.card X : ℝ)) ∧
    ∀ P : POVM X H, (∑ x,ev (P.effect x) (A x))≤2/(Fintype.card X : ℝ) := by
  classical
  let N : ℝ := Fintype.card X
  let d : ℝ := mass (1:Mat H)
  let v : ℝ := N⁻¹
  let u : ℝ := v/d
  have hv : 0<v := inv_pos.mpr hn
  have hu : 0<u := div_pos hv hd
  have hvN : v*N=1 := inv_mul_cancel₀ hn.ne'
  have hud : u*d=v := div_mul_cancel₀ _ hd.ne'
  let Hx := hscore s t G
  have hherm (x : X) := hermScore s t G herm x
  have hsq (x : X) : Hx x*Hx x=1 := by
    have hh := FiniteRecords.Clifford.seriesSquare Finset.univ G (fun i => t i*s i x) square anti
    have hsingle (i : I) : (t i * s i x)^2=t i^2 := by rw [mul_pow,sgn,mul_one]
    simp only [hsingle,hnorm,one_smul] at hh
    exact hh
  have hHx (O : Mat H) (x : X) : ev O (Hx x)=∑ i,(t i*s i x)*ev O (G i) := by
    simp [Hx,hscore,scale,ev,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum]
  have tr0 (x : X) : mass (Hx x)=0 := by
    unfold mass
    rw [hHx]
    change ∑ i,(t i*s i x)*mass (G i)=0
    simp [htr]
  have hsum : ∑ x,Hx x=0 := by
    unfold Hx hscore
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [scale_sum,←Finset.mul_sum,bal,mul_zero]
    simp [scale]
  let A (x : X) := scale u (1+Hx x)
  have massA (x : X) : mass (A x)=v := by
    change ev 1 (scale u _) = v
    rw [ev_rightScale,ev_add_right]
    change u*(d+mass (Hx x))=v
    rw [tr0,add_zero,hud]
  have hA : physical A := by
    refine ⟨fun x => scale_pos (plusObsPSD (hherm x) (hsq x)) hu.le,?_⟩
    simp only [massA,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simpa [mul_comm] using hvN
  have scorei (i : I) (O : Mat H) : bias (s i) A O = u*N*t i*ev O (G i) := by
    have group (x : X) : s i x * ev O (A x) =
       (s i x)*(u*ev O 1) + ∑ j,(u*t j*ev O (G j))*(s i x*s j x) := by
      simp only [A,ev_rightScale,ev_add_right,hHx,mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold bias
    simp_rw [group]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,bal,zero_mul,zero_add,Finset.sum_comm]
    simp_rw [← Finset.mul_sum,orth]
    rw [Finset.sum_eq_single i,if_pos rfl]
    · ring
    · intro j _ hji
      rw [if_neg (Ne.symm hji),mul_zero]
    · simp
  have invBound (i : I) (O : Mat H) (hO : observable O) : bias (s i) A O ≤ t i := by
    rw [scorei]
    have m := mul_le_mul_of_nonneg_left (traceInvUB hO (invObs (herm i) (square i)))
      (mul_nonneg (mul_nonneg hu.le hn.le) (ht i))
    change _ ≤ u*N*t i*d at m
    have eq : u*N*t i*d=t i := by calc
      _ = u*d*N*t i := by ring
      _ = _ := by rw [hud,hvN,one_mul]
    rwa [eq] at m
  have hb : reaches s A t := by
    intro i
    refine ⟨⟨G i,invObs (herm i) (square i),?_⟩,invBound i⟩
    rw [scorei]
    have p : ev (G i) (G i)=d := by simp [ev,d,mass,square]
    rw [p]
    calc _ = (u*d)*N*t i := by ring
         _ = t i := by rw [hud,hvN,one_mul]
  let P : POVM X H :=
    { effect := fun x => scale v (1+Hx x)
      psd := fun x => scale_pos (plusObsPSD (hherm x) (hsq x)) hv.le
      complete := by
        simp only [scale,←Finset.smul_sum,Finset.sum_add_distrib,hsum,add_zero,
          Finset.sum_const,Finset.card_univ]
        rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
        have hC : (v:ℂ)*(Fintype.card X : ℂ)=1 := by exact_mod_cast hvN
        rw [hC,one_smul] }
  have hfix (x : X) : ev (P.effect x) (A x)= 2*v*mass (A x) := by
    have mh : (1+Hx x)*(1+Hx x)= (1+Hx x)+(1+Hx x) := by noncomm_ring [hsq x]
    change ev (scale v _) (scale u _) = 2*v*ev 1 (scale u _)
    rw [ev_rightScale,ev_rightScale]
    change u*ev ((v:ℂ) • _) _ = _
    rw [ev_scale]
    simp only [ev,mh,trace_add,Complex.add_re,one_mul]
    ring
  have cap : cert A (scale (2*u) 1) (2*v) := by
    refine ⟨fun x => ?_,?_⟩
    · have eq : scale (2*u) 1 - A x = scale u (1-Hx x) := by
        unfold A scale
        push_cast
        module
      rw [eq]
      exact scale_pos (invObs (hherm x) (hsq x)).1 hu.le
    · unfold mass
      rw [ev_rightScale]
      change 2*u*d=2*v
      linarith only [congrArg (fun z : ℝ => 2*z) hud]
  refine ⟨A,hA,hb,⟨P,?_⟩,?_⟩
  · simp_rw [hfix]
    rw [←Finset.mul_sum,hA.2,mul_one]
    rfl
  · intro P
    exact measurementBound A _ _ cap P

#print axioms exactSphere
end WordDecisions
