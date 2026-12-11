import DecoderSoundness
import Mathlib.Data.Matrix.Notation

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry Recovery
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Recovery.FairThree
abbrev W := Fin 8
abbrev H := Fin 4
abbrev Bit := Fin 3
abbrev RM := Matrix H H ℚ

def P : W→RM := ![
!![(1), (0), (0), (0); (0), (0), (0), (0); (0), (0), (0), (0); (0), (0), (0), (0)],
!![(1/3), (-1/3), (1/3), (0); (-1/3), (1/3), (-1/3), (0); (1/3), (-1/3), (1/3), (0); (0), (0), (0), (0)],
!![(1/3), (1/3), (0), (-1/3); (1/3), (1/3), (0), (-1/3); (0), (0), (0), (0); (-1/3), (-1/3), (0), (1/3)],
!![(0), (0), (0), (0); (0), (1), (0), (0); (0), (0), (0), (0); (0), (0), (0), (0)],
!![(1/3), (0), (-1/3), (1/3); (0), (0), (0), (0); (-1/3), (0), (1/3), (-1/3); (1/3), (0), (-1/3), (1/3)],
!![(0), (0), (0), (0); (0), (0), (0), (0); (0), (0), (1), (0); (0), (0), (0), (0)],
!![(0), (0), (0), (0); (0), (0), (0), (0); (0), (0), (0), (0); (0), (0), (0), (1)],
!![(0), (0), (0), (0); (0), (1/3), (1/3), (1/3); (0), (1/3), (1/3), (1/3); (0), (1/3), (1/3), (1/3)]]

def chi (i:Bit) (x:W) : ℚ := if x.val.testBit i.val then -1 else 1
def diff (i:Bit) : RM := ∑x,chi i x • P x

theorem projectorTables :
    (∀ x,(P x).transpose=P x ∧ P x*P x=P x ∧ (P x).trace=1) ∧
    (∑x,P x)=2 • (1:RM) ∧ ∀i,diff i*diff i=(8/3:ℚ) • (1:RM) := by decide +kernel

def lift : RM →+* Mat H := (Rat.castHom ℂ).mapMatrix
def proj (x:W):Mat H:=lift (P x)
def delta (i:Bit):Mat H:=scale (1/8) (lift (diff i))
def A (x:W):Mat H:=scale (1/8) (proj x)
def sig (i:Bit) (x:W):ℝ := (chi i x:ℝ)

theorem lift_smul (z:ℚ) (V:RM) : lift (z • V)=(z:ℂ) • lift V := by
  ext i j
  change (((z*(V i j)):ℚ):ℂ)=(z:ℂ)*(V i j:ℂ)
  push_cast; rfl

theorem projH (x:W) : (proj x).IsHermitian := by
  ext i j
  have h:=congrArg (fun T:RM => T i j) (projectorTables.1 x).1
  change P x j i=P x i j at h
  change star (P x j i:ℂ)=(P x i j:ℂ)
  simp [h]

theorem projSq (x:W) : proj x*proj x=proj x := by
  simpa only [proj,map_mul] using congrArg lift (projectorTables.1 x).2.1

theorem projPSD (x:W) : (proj x).PosSemidef := by
  simpa only [(projH x).eq,projSq] using Matrix.posSemidef_conjTranspose_mul_self (proj x)

theorem projCompPSD (x:W) : (1-proj x).PosSemidef := by
  have h : (1-proj x).IsHermitian:=Matrix.isHermitian_one.sub (projH x)
  have sq : (1-proj x)*(1-proj x)=1-proj x := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,projSq];abel
  have hp:=Matrix.posSemidef_conjTranspose_mul_self ((1:Mat H)-proj x)
  rw [h.eq,sq] at hp;exact hp

theorem projMass (x:W) : mass (proj x)=1 := by
  have h:=congrArg (fun q:ℚ => (q:ℂ)) (projectorTables.1 x).2.2
  change ((∑i,P x i i:ℚ):ℂ)=_ at h
  push_cast at h
  simpa [mass,ev,Matrix.trace,proj,lift] using congrArg Complex.re h

theorem projSum : (∑x,proj x)=(2:ℂ) • (1:Mat H) := by
  have h:=congrArg lift projectorTables.2.1
  simpa [proj,map_nsmul,two_smul] using h

theorem physicalFour : physical A := by
  refine ⟨fun x=>scale_pos (projPSD x) (by norm_num),?_⟩
  have v (x:W) : mass (A x)=1/8 := by
    change ev 1 (scale (1/8) (proj x))=_
    rw [ev_rightScale];change _*mass (proj x)=_;rw [projMass];ring
  norm_num [v]

def decoding : POVM W H where
  effect x:=scale (1/2) (proj x)
  psd x:=scale_pos (projPSD x) (by norm_num)
  complete:=by
    simp only [scale,←Finset.smul_sum,projSum,smul_smul]
    norm_num

theorem wholeExact : score A decoding=1/2 ∧ ∀N:POVM W H,score A N≤1/2 := by
  have self (x:W):ev (proj x) (proj x)=1:= by simpa [ev,projSq,mass] using projMass x
  constructor
  · change (∑x,ev (scale (1/2) (proj x)) (scale (1/8) (proj x)))=_
    have each (x:W) : ev (scale (1/2) (proj x)) (scale (1/8) (proj x))=1/16 := by
      rw [ev_rightScale,scale,ev_scale,self];norm_num
    simp only [each];norm_num
  · intro N
    apply measurementBound A (scale (1/8) 1) _ _ N
    refine ⟨fun x => ?_,?_⟩
    · simpa only [A,scale,smul_sub] using scale_pos (projCompPSD x) (s:=(1/8)) (by norm_num)
    · change ev 1 (scale (1/8) 1)=_;rw [ev_rightScale]
      change _*mass (1:Mat H)=_;rw [mass_one];norm_num

theorem bitDiff (i:Bit) : contrast (sig i) A=delta i := by
  unfold contrast delta A diff
  rw [map_sum,scale,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [lift_smul]
  simp only [sig,scale,proj,smul_smul,Complex.ofReal_ratCast]
  congr 1;ring

theorem deltaSq (i:Bit) : delta i*delta i=scale (1/24) 1 := by
  have h:=congrArg lift (projectorTables.2.2 i)
  simp only [map_mul,lift_smul,map_one] at h
  simp only [delta,scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h]
  norm_num

def readBit (i:Bit):Mat H:=scale (2*Real.sqrt 6) (delta i)

theorem obsInvolution {O:Mat H} (h:O.IsHermitian) (sq:O*O=1) : observable O := by
  constructor <;> (
    first | apply projectionTest (Matrix.isHermitian_one.sub h) | apply projectionTest (Matrix.isHermitian_one.add h)
    intro P hp _
    first
    | have hh:=ev_nonneg hp (squarePSD (Matrix.isHermitian_one.sub h))
      simp only [sub_mul,mul_sub,one_mul,mul_one,sq,ev_sub_right] at hh
      rw [ev_sub_right];linarith
    | have hh:=ev_nonneg hp (squarePSD (Matrix.isHermitian_one.add h))
      simp only [add_mul,mul_add,one_mul,mul_one,sq,ev_add_right] at hh
      rw [ev_add_right];linarith)

theorem bitOptimal (i:Bit) : observable (readBit i) ∧ bias (sig i) A (readBit i)=Real.sqrt 6/3 ∧
    ∀O:Mat H,observable O→bias (sig i) A O≤Real.sqrt 6/3 := by
  let d:=delta i
  have dh:d.IsHermitian:= by change (delta i).IsHermitian;rw [←bitDiff];exact contrastHerm _ _ physicalFour
  have ds:d*d=scale (1/24) 1:=deltaSq i
  have oh:(readBit i).IsHermitian:=hermScale _ dh
  have rt:=Real.sq_sqrt (show (0:ℝ)≤6 by norm_num)
  have const:(2*Real.sqrt 6)*((2*Real.sqrt 6)*(1/24))=1:=by nlinarith
  have oc:readBit i*readBit i=1:=by
    simp only [readBit,scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,deltaSq]
    simp only [scale,smul_smul,←Complex.ofReal_mul,const,Complex.ofReal_one,one_smul]
  have ob:=obsInvolution oh oc
  have dm:ev (delta i) (delta i)=1/6:=by
    simp only [ev,deltaSq,scale,trace_smul,trace_one];norm_num
  have ew:bias (sig i) A (readBit i)=Real.sqrt 6/3:=by
    rw [biasContrast,bitDiff,readBit,scale,ev_scale,dm];ring
  refine ⟨ob,ew,?_⟩
  intro O hO
  have a:=ev_nonneg hO.1 ob.2
  have b:=ev_nonneg hO.2 ob.1
  simp only [ev_sub,ev_add,ev_add_right,ev_sub_right] at a b
  have u:ev (1:Mat H) 1=4:= by norm_num [ev,Matrix.trace]
  have rpos:0<Real.sqrt 6:=Real.sqrt_pos.mpr (by norm_num)
  rw [biasContrast,bitDiff]
  simp only [readBit,ev_rightScale] at a b
  have h : (2*Real.sqrt 6)*ev O (delta i)≤4:=by linarith
  apply le_of_mul_le_mul_left (a:=2*Real.sqrt 6) _ (by positivity)
  nlinarith only [h,rt]

theorem sharpRatio : (1-score A decoding)=
    (3+Real.sqrt 6)*((1-(∑i:Bit,bias (sig i) A (readBit i))/3)/2) ∧
    0<(1-(∑i:Bit,bias (sig i) A (readBit i))/3)/2 := by
  have q:=fun i=> (bitOptimal i).2.1
  have hs:Real.sqrt 6 ^ 2=6:=Real.sq_sqrt (by norm_num)
  have nz:=Real.sqrt_nonneg 6
  rw [wholeExact.1]
  simp only [q,Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul]
  constructor <;> norm_num <;> nlinarith

#print axioms projectorTables
#print axioms physicalFour
#print axioms wholeExact
#print axioms bitOptimal
#print axioms sharpRatio
end Recovery.FairThree
