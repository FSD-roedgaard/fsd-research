import FlagConvexity
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords.Flag

private theorem tr1 : ev (1:M1) 1=1 := by simp [ev,trace]
private theorem atomEv (Q : M1) (c : ℝ) : ev Q (atom c) = c*ev Q 1 := by
  rw [ev_comm Q _,atom,ev_scale,ev_comm (1:M1) Q]
private theorem blind (w v p q s t : ℝ) (hw : 0≤w) (hv : 0≤v)
    (p0 : 0≤p) (q0 : 0≤q) (s0 : 0≤s) (t0 : 0≤t) (mass : p+q+s+t=1)
    (bq : q≤p) (bs : s≤p) (bt : t≤p) (g1 : 0≤p-q+s-t) (g2 : 0≤p-q-s+t) :
    ∃ S : Ensemble (Fin 1), Realizes w v (w*(p-q+s-t)+v*(p-q-s+t)) p S := by
  let S : Ensemble (Fin 1) := ⟨atom p,atom q,atom s,atom t,
    sc Matrix.PosSemidef.one p0,sc Matrix.PosSemidef.one q0,sc Matrix.PosSemidef.one s0,
    sc Matrix.PosSemidef.one t0,by simpa only [atomEv,tr1,mul_one] using mass⟩
  have score (O T : M1) : bias w v S O T =
      w*((p-q+s-t)*ev O 1)+v*((p-q-s+t)*ev T 1) := by
    simp only [bias,dFirst,dSecond,S,ev_add_right,ev_sub_right,atomEv]
    ring
  refine ⟨S,?_⟩
  constructor
  · intro Q
    have norm := congrArg (fun M : M1 => ev M 1) Q.total
    dsimp only at norm
    simp only [ev_add,tr1] at norm
    have sum := congrArg (fun x : ℝ => p*x) norm
    dsimp only at sum
    simp only [word,S,guess,atomEv]
    linarith only [sum,mul_le_mul_of_nonneg_right bq (ev_nonneg Q.p2 Matrix.PosSemidef.one),
      mul_le_mul_of_nonneg_right bs (ev_nonneg Q.p3 Matrix.PosSemidef.one),
      mul_le_mul_of_nonneg_right bt (ev_nonneg Q.p4 Matrix.PosSemidef.one)]
  · let Q : FourPOVM (Fin 1) := ⟨1,0,0,0,Matrix.PosSemidef.one,Matrix.PosSemidef.zero,
      Matrix.PosSemidef.zero,Matrix.PosSemidef.zero,by simp⟩
    refine ⟨Q,?_⟩
    simp [word,guess,S,Q,atomEv,tr1,ev,atom,trace]
  · intro O T ho ht
    rw [score]
    have o := ev_nonneg ho.1 (Matrix.PosSemidef.one (n:=Fin 1) (R:=ℂ))
    have v' := ev_nonneg ht.1 (Matrix.PosSemidef.one (n:=Fin 1) (R:=ℂ))
    rw [ev_sub,tr1] at o v'
    exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg g1 o]) hw)
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg g2 v']) hv)
  · have pos : Obs (1:M1) := ⟨by simp [Matrix.PosSemidef.zero],Matrix.PosSemidef.one.add Matrix.PosSemidef.one⟩
    exact ⟨1,1,pos,pos,by rw [score,tr1];ring⟩

theorem threeBlindVertices (w v : ℝ) (hw : 0≤w) (hv : 0≤v) (sum : w+v=1) :
    (∃ S : Ensemble (Fin 1), Realizes w v 0 (1/4) S) ∧
    (∃ S : Ensemble (Fin 1), Realizes w v (1/3) (1/3) S) ∧
    (∃ S : Ensemble (Fin 1), Realizes w v 1 1 S) := by
  have f := blind w v (1/4) (1/4) (1/4) (1/4) hw hv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g := blind w v (1/3) 0 (1/3) (1/3) hw hv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := blind w v 1 0 0 0 hw hv (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨F,hF⟩ := f
  obtain ⟨G,hG⟩ := g
  obtain ⟨H,hH⟩ := h
  exact ⟨⟨F,by convert hF using 1; ring⟩,⟨G,by convert hG using 1; linarith⟩,
    ⟨H,by convert hH using 1; linarith⟩⟩

theorem qubitVertex (w v r : ℝ) (hw : 0≤w) (hv : 0≤v) (hr : 0<r) (sq : r^2=w^2+v^2) :
    ∃ S : Ensemble (Fin 2), Realizes w v r (1/2) S := by
  let u := w/r
  let t := v/r
  have h : u^2+t^2=1 := by dsimp [u,t];field_simp;nlinarith
  have val : w*u+v*t=r := by dsimp [u,t];field_simp;nlinarith
  let S : Ensemble (Fin 2) := ⟨bloch u t,bloch (-u) (-t),bloch u (-t),bloch (-u) t,
    blochPos _ _ h,blochPos _ _ (by nlinarith),blochPos _ _ (by nlinarith),
    blochPos _ _ (by nlinarith),by simp only [blochTrace];norm_num⟩
  refine ⟨S,fun Q => capBound _ _ h Q,⟨qubitPOVM u t h,qubitPOVM_success u t h⟩,?_,?_⟩
  · intro O T o p
    have bounds := optimalQubitBits u t (div_nonneg hw hr.le) (div_nonneg hv hr.le)
      O T o.1 o.2 p.1 p.2
    exact val ▸ add_le_add (mul_le_mul_of_nonneg_left bounds.1 hw) (mul_le_mul_of_nonneg_left bounds.2 hv)
  · obtain ⟨o,p,y,z⟩ := pauliEffects
    exact ⟨px,pz,⟨o,p⟩,⟨y,z⟩,by simpa only [bias,S,(qubitBias u t).1,(qubitBias u t).2] using val⟩

 
theorem allSegments (w v r t : ℝ) (hw : 0≤w) (hv : 0≤v) (sum : w+v=1)
    (hr : 0<r) (sq : r^2=w^2+v^2) (ht : 0≤t) (ht' : t≤1) :
    (∃ S : Ensemble (Fin 1 ⊕ Fin 1),Realizes w v (t*0+(1-t)*(1/3)) (t*(1/4)+(1-t)*(1/3)) S) ∧
    (∃ S : Ensemble (Fin 1 ⊕ Fin 2),Realizes w v (t*(1/3)+(1-t)*r) (t*(1/3)+(1-t)*(1/2)) S) ∧
    (∃ S : Ensemble (Fin 2 ⊕ Fin 1),Realizes w v (t*r+(1-t)*1) (t*(1/2)+(1-t)*1) S) := by
  obtain ⟨⟨F,f⟩,⟨G,g⟩,⟨H,h⟩⟩ := threeBlindVertices w v hw hv sum
  obtain ⟨J,j⟩ := qubitVertex w v r hw hv hr sq
  exact ⟨⟨_,realizesBlend t ht ht' f g⟩,⟨_,realizesBlend t ht ht' g j⟩,
    ⟨_,realizesBlend t ht ht' j h⟩⟩

#print axioms allSegments
end FiniteRecords.Flag
