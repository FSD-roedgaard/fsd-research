import PauliSharp

 
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords

def Admissible (w v a b : ℝ) : Prop :=
  ∀ (d : ℕ) (pp mm pm mp : Mat (Fin d)),
    pp.PosSemidef → mm.PosSemidef → pm.PosSemidef → mp.PosSemidef →
    ev 1 pp + ev 1 mm + ev 1 pm + ev 1 mp = 1 →
    ∃ Q : FourPOVM (Fin d), ∀ O T : Mat (Fin d),
      ((1:Mat (Fin d))-O).PosSemidef → ((1:Mat (Fin d))+O).PosSemidef →
      ((1:Mat (Fin d))-T).PosSemidef → ((1:Mat (Fin d))+T).PosSemidef →
      a+b*(w*ev O (dFirst pp mm pm mp) + v*ev T (dSecond pp mm pm mp)) ≤ guess Q pp mm pm mp

abbrev M1 := Mat (Fin 1)
def atom (c : ℝ) : M1 := (c:ℂ) • (1:M1)
private theorem atomPos (c : ℝ) (hc : 0≤c) : (atom c).PosSemidef := by
  change ((c:ℂ) • (1:M1)).PosSemidef
  rw [← rep_const (1:Uni (Fin 1))]
  exact (rep_pos_iff _ _).mpr (fun _ => hc)

private theorem ev_atom (Q : M1) (c : ℝ) : ev Q (atom c) = c*ev Q 1 := by
  rw [ev_comm Q _,atom,ev_scale,ev_comm (1:M1) Q]
private theorem tr_one : ev (1:M1) 1=1 := by simp [ev,trace]
private theorem atom_mass (c : ℝ) : ev 1 (atom c)=c := by rw [ev_atom,tr_one,mul_one]

 
private theorem blindNecessary (w v a b : ℝ) (valid : Admissible w v a b)
    (p q s t cap : ℝ) (hp : 0≤p) (hq : 0≤q) (hs : 0≤s) (ht : 0≤t)
    (h0 : p+q+s+t=1) (bp : p≤cap) (bq : q≤cap) (bs : s≤cap) (bt : t≤cap) :
    a+b*(w*(p-q+s-t)+v*(p-q-s+t)) ≤ cap := by
  obtain ⟨Q,hh⟩ := valid 1 _ _ _ _ (atomPos _ hp) (atomPos _ hq) (atomPos _ hs) (atomPos _ ht)
    (by simpa only [atom_mass] using h0)
  have z : ((1:M1)-1).PosSemidef := by simp [Matrix.PosSemidef.zero]
  have pos : ((1:M1)+1).PosSemidef := Matrix.PosSemidef.one.add Matrix.PosSemidef.one
  have le := hh 1 1 z pos z pos
  simp only [dFirst,dSecond,ev_add_right,ev_sub_right,atom_mass,guess,ev_atom,tr_one,mul_one] at le
  have mass := congrArg (fun M : M1 => ev M 1) Q.total
  dsimp only at mass
  simp only [ev_add,tr_one] at mass
  have big := congrArg (fun x : ℝ => cap*x) mass
  dsimp only at big
  linarith only [le,big,
    mul_le_mul_of_nonneg_right bp (ev_nonneg Q.p1 Matrix.PosSemidef.one),
    mul_le_mul_of_nonneg_right bq (ev_nonneg Q.p2 Matrix.PosSemidef.one),
    mul_le_mul_of_nonneg_right bs (ev_nonneg Q.p3 Matrix.PosSemidef.one),
    mul_le_mul_of_nonneg_right bt (ev_nonneg Q.p4 Matrix.PosSemidef.one)]

private theorem qubitNecessary (w v r a b : ℝ) (hr : 0<r) (hr2 : r^2=w^2+v^2)
    (valid : Admissible w v a b) : 2*a+2*r*b≤1 := by
  let u := w/r
  let t := v/r
  have h : u^2+t^2=1 := by dsimp [u,t]; field_simp; nlinarith
  have val : w*u+v*t=r := by dsimp [u,t]; field_simp; nlinarith
  obtain ⟨Q,hh⟩ := valid 2 _ _ _ _ (blochPos u t h)
    (blochPos (-u) (-t) (by nlinarith)) (blochPos u (-t) (by nlinarith))
    (blochPos (-u) t (by nlinarith)) (by simp only [blochTrace]; norm_num)
  obtain ⟨o1,o2,t1,t2⟩ := pauliEffects
  have le := hh px pz o1 o2 t1 t2
  rw [(qubitBias u t).1,(qubitBias u t).2,val] at le
  linarith [capBound u t h Q]

 
theorem exactAffineFrontier (w v r a b : ℝ) (hw : 0≤w) (hv : 0≤v) (hwv : w+v=1)
    (hr : 0≤r) (hr2 : r^2=w^2+v^2) (hb : 0≤b) :
    Admissible w v a b ↔ a+b≤1 ∧ 2*a+2*r*b≤1 ∧ 3*a+b≤1 ∧ 4*a≤1 := by
  constructor
  · intro valid
    have hpos : 0<r := by
      by_contra! h
      have hz : r=0 := le_antisymm h hr
      rw [hz] at hr2
      nlinarith [sq_nonneg (w-v)]
    have hOne := blindNecessary w v a b valid 1 0 0 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hThree := blindNecessary w v a b valid (1/3) 0 (1/3) (1/3) (1/3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hFour := blindNecessary w v a b valid (1/4) (1/4) (1/4) (1/4) (1/4) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have wv := congrArg (fun x : ℝ => b*x) hwv
    dsimp only at wv
    exact ⟨by linarith,qubitNecessary w v r a b hpos hr2 valid,by linarith,by linarith⟩
  · rintro ⟨h1,h2,h3,h4⟩ d pp mm pm mp hp hm hx hy norm
    exact twoBitSupport pp mm pm mp hp hm hx hy norm w v r a b hw hv hwv hr hr2 hb h1 h2 h3 h4

#print axioms exactAffineFrontier
end FiniteRecords
