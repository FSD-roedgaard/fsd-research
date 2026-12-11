import Volume
import Mathlib.Data.Nat.Log

namespace C04Params
open Real Filter
open scoped Topology

/-- Select either an unlifted polynomial length or a dyadically lifted
    quadratic base. The exposed loss fraction is at most 1/(k+1). -/
theorem select (m k : ℕ) (hk : 2≤k) (hm : 2*k≤m) :
    ∃ n t : ℕ, k<n ∧ n+1≤(k+1)^8 ∧ min m (k*k)≤n ∧
      m*(k+1) ≤ n*2^t*(k+1)+m ∧ n*2^t≤m ∧
      ((n=m ∧ t=0) ∨ (0<t ∧ n+k≤2^t ∧ (n+k)*2^t≤m)) := by
  let h := (k+1)^2
  have hp : 0<h := by dsimp [h];positivity
  have hfour : 4≤h := by dsimp [h];nlinarith
  have cap : 4*h^2+1 ≤ (k+1)^8 := by
    change 4*h^2+1≤(k+1)^8
    have eq : (k+1)^8=h^2*h^2 := by dsimp [h];ring
    rw [eq]
    have h5 : 5≤h^2 := by nlinarith
    have hh := Nat.mul_le_mul_right (h^2) h5
    nlinarith only [hh,h5]
  by_cases direct : m<4*h^2
  · refine ⟨m,0,by omega,by omega,min_le_left _ _,?_,by simp,Or.inl ⟨rfl,rfl⟩⟩
    simp
  · let u := m/h
    let t := Nat.log 2 u
    let q := 2^t
    have big : 4*h≤u := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
    have up : u≠0 := by omega
    have qp : 0<q := by dsimp [q];positivity
    have q1 : q≤u := Nat.pow_log_le_self 2 up
    have q2 : u<2*q := by
      simpa [q,t,pow_succ,Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<2) u)
    have qbig : 2*h<q := by omega
    have tpos : 0<t := by
      by_contra! z
      have zt : t=0 := Nat.eq_zero_of_le_zero z
      have qone : q=1 := by change 2^t=1;rw [zt];rfl
      omega
    have qhm : q*h≤m := (Nat.le_div_iff_mul_le hp).mp q1
    have mqh : m<2*q*h := (Nat.div_lt_iff_lt_mul hp).mp q2
    let a := m/q
    let n := a-k
    have ha : h≤a := (Nat.le_div_iff_mul_le qp).mpr (by simpa [Nat.mul_comm] using qhm)
    have ah : a<2*h := (Nat.div_lt_iff_lt_mul qp).mpr (by nlinarith only [mqh])
    have hn : k≤a := by dsimp [h] at ha;nlinarith
    have rec : n+k=a := Nat.sub_add_cancel hn
    have nn : k*k≤n := by dsimp [h] at ha;nlinarith only [ha,rec]
    have prod : a*q≤m := Nat.div_mul_le_self m q
    have pu : m < (a+1)*q := (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self a)
    have nq : n*q≤m := le_trans (Nat.mul_le_mul_right _ (by omega : n≤a)) prod
    have loss : m*(k+1) ≤ n*q*(k+1)+m := by
      have et : m≤n*q+(k+1)*q := by nlinarith only [pu,congrArg (fun z:ℕ=>z*q) rec]
      have le := Nat.mul_le_mul_right (k+1) et
      dsimp [h] at qhm
      nlinarith only [le,qhm]
    refine ⟨n,t,?_,?_,(min_le_right _ _).trans nn,loss,nq,Or.inr ⟨tpos,?_,?_⟩⟩
    · nlinarith only [hk,nn]
    · have : n+1 ≤ 4*h^2+1 := by nlinarith only [ah,rec,hfour]
      exact this.trans cap
    · rw [rec];omega
    · rw [rec];exact prod

#print axioms select
end C04Params
