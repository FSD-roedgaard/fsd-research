import Tensor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace C04Scalar
open Real C04Tensor

/-- A nonasymptotic certificate for the two-symbol hypercontractive ratio. -/
theorem one_ratio {p θ τ η : ℝ} (p1 : 1<p) (p2 : p≤11/10)
    (inv : θ*p=1) (tp : 0<τ) (ep : 0<η)
    (tcal : τ^(p-1) = 1/2) (ecal : η^(p-1)=3/5)
    (big : (1/16:ℝ)^(p-1) ≥ 99/100) (two : (2:ℝ)^(2-2*θ) ≤ 101/100)
    {t : ℝ} (ht : 0≤t) (fit : t≤1) :
    1+t+t^2 ≤ (1+(1-θ)*τ+η^2)*(1+t^p)^(2*θ) := by
  have pp : 0<p := by linarith
  have θp : 0<θ := by nlinarith
  have θle : θ≤1 := by nlinarith
  have θ2 : 1≤2*θ := by nlinarith
  have amp : 1≤1+(1-θ)*τ+η^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr θle) tp.le,sq_nonneg η]
  have tp0 : 0≤t^p := rpow_nonneg ht _
  have tpos : 0<1+t^p := by linarith
  have denom := Real.one_le_rpow (show 1≤1+t^p by linarith) (by positivity : 0≤2*θ)
  by_cases trivial : 1+t+t^2 ≤ (1+t^p)^(2*θ)
  · exact trivial.trans (le_mul_of_one_le_left (by positivity) amp)
  have th : t≠0 := by
    rintro rfl
    simp [zero_rpow pp.ne'] at trivial
  have pos := lt_of_le_of_ne ht (Ne.symm th)
  have tpow : t^p=t*t^(p-1) := by calc
    _ = t^((1:ℝ)+(p-1)) := by congr 1;ring
    _ = _ := by rw [rpow_add pos,rpow_one]
  have small : t<1/16 := by
    apply lt_of_not_ge
    intro tall
    have tnear := big.trans (rpow_le_rpow (by norm_num) tall (by linarith))
    have linear : (99/100)*t≤t^p := by rw [tpow];nlinarith only [mul_le_mul_of_nonneg_left tnear ht]
    have tbound : t^p≤1 := rpow_le_one ht fit pp.le
    have denbound := (rpow_le_rpow (by positivity : 0≤1+t^p)
      (show 1+t^p≤2 by linarith) (by linarith : 0≤2-2*θ)).trans two
    have eq : (1+t^p)^2 = (1+t^p)^(2*θ)*(1+t^p)^(2-2*θ) := by
      rw [←rpow_add tpos];norm_num
    have strict := lt_of_not_ge trivial
    have w := mul_le_mul_of_nonneg_left denbound (rpow_nonneg tpos.le (2*θ))
    have upper : (1+t^p)^2 < (1+t+t^2)*(101/100) := by nlinarith only [eq,w,strict]
    have lower := sq_le_sq' (by nlinarith only [ht,tp0,linear]) (by linarith only [linear] : 1+99/100*t≤1+t^p)
    nlinarith only [upper,lower,tall,mul_nonneg ht (sub_nonneg.mpr fit)]
  have bern := one_add_mul_self_le_rpow_one_add (by linarith : -1≤t^p) θ2
  have u : t^(p-1) ≤ 3/5 := by
    rw [tpow] at bern
    have lt := lt_of_not_ge trivial
    rw [tpow] at lt
    have aux : 2*θ*t^(p-1) ≤ 1+t := by
      apply (mul_le_mul_iff_of_pos_left pos).mp
      nlinarith only [bern,lt]
    have hprod := mul_le_mul_of_nonneg_right aux pp.le
    have hh : 2*t^(p-1) ≤ (1+t)*p := by
      calc
        _ = (2*θ*t^(p-1))*p := by rw [show 2*θ*t^(p-1)*p=2*t^(p-1)*(θ*p) by ring,inv,mul_one]
        _ ≤ _ := hprod
    nlinarith only [hh,mul_le_mul_of_nonneg_left p2 (show 0≤1+t by linarith),small]
  have tel : t≤η := (Real.rpow_le_rpow_iff ht ep.le (by linarith : 0<p-1)).mp (by simpa [ecal] using u)
  have tang := one_add_mul_self_le_rpow_one_add (show -1≤t/τ-1 by have := div_nonneg ht tp.le;linarith) p1.le
  rw [show 1+(t/τ-1)=t/τ by ring,div_rpow ht tp.le] at tang
  have tcp : τ^p=τ/2 := by
    rw [show p=(p-1)+1 by ring,rpow_add tp,rpow_one,tcal];ring
  rw [tcp] at tang
  have tg := (le_div_iff₀ (by positivity : 0<τ/2)).mp tang
  have eq : (t/τ)*τ=t := div_mul_cancel₀ _ tp.ne'
  have ymm : t - 2*θ*t^p ≤ (1-θ)*τ := by
    have ht' : τ+p*(t-τ) ≤ 2*t^p := by
      calc
        _ = (1+p*(t/τ-1))*τ := by nlinarith [congrArg (fun z:ℝ => p*z) eq]
        _ ≤ _ := by linarith only [tg]
    have v := mul_le_mul_of_nonneg_left ht' θp.le
    nlinarith only [v,congrArg (fun z:ℝ => z*(t-τ)) inv]
  have sq := sq_le_sq' (by linarith) tel
  have er0 : 0≤(1-θ)*τ+η^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr θle) tp.le,sq_nonneg η]
  have bound := mul_le_mul_of_nonneg_left denom er0
  nlinarith only [bern,ymm,sq,bound]

/-- Convert the normalized scalar ratio to Tensor.Local without any analytic norm assumption. -/
theorem homogeneous {p θ U : ℝ} (_pp : 0<p) (hθ : 0<θ) (inv : θ*p=1)
    (_hu : 1≤U)
    (all : ∀ t : ℝ, 0≤t → t≤1 → 1+t+t^2 ≤ U*(1+t^p)^(2*θ)) :
    Local θ U := by
  intro a b ha hb
  suffices h : ∀ x y : ℝ, 0< x → 0≤y → y≤x →
    (x^θ)^2+x^θ*y^θ+(y^θ)^2 ≤ U*((x+y)^θ)^2 by
    rcases le_total b a with hba|hab
    · by_cases az : a=0
      · have bz : b=0 := by linarith
        simp [az,bz,zero_rpow hθ.ne']
      · exact h a b (lt_of_le_of_ne ha (Ne.symm az)) hb hba
    · by_cases bz : b=0
      · have az : a=0 := by linarith
        simp [az,bz,zero_rpow hθ.ne']
      · have wh := h b a (lt_of_le_of_ne hb (Ne.symm bz)) ha hab
        rw [add_comm b a] at wh
        nlinarith only [wh]
  intro x y hx hy hxy
  let t := (y/x)^θ
  have rat := div_nonneg hy hx.le
  have tp0 : 0≤t := rpow_nonneg rat _
  have tp1 : t≤1 := rpow_le_one rat ((div_le_one hx).mpr hxy) hθ.le
  have eq : t^p=y/x := by dsimp [t];rw [←rpow_mul rat,inv,rpow_one]
  have raw := all t tp0 tp1
  rw [eq] at raw
  have yexpr : x^θ*t=y^θ := by dsimp [t];rw [←mul_rpow hx.le rat,mul_div_cancel₀ _ hx.ne']
  have base : x*(1+y/x)=x+y := by field_simp
  have right : (x^θ)^2*(1+y/x)^(2*θ) = ((x+y)^θ)^2 := by
    rw [←base,mul_rpow hx.le (by linarith only [rat]),mul_pow]
    rw [show 2*θ=θ*(2:ℝ) by ring,rpow_mul (by linarith only [rat]) θ,Real.rpow_two]
  calc
    _ = (x^θ)^2*(1+t+t^2) := by rw [←yexpr];ring
    _ ≤ (x^θ)^2*(U*(1+y/x)^(2*θ)) := mul_le_mul_of_nonneg_left raw (sq_nonneg _)
    _ = _ := by rw [←right];ring

#print axioms one_ratio
#print axioms homogeneous
end C04Scalar
