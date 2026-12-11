import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

 
noncomputable section
namespace FiniteRecords.Clifford
variable {E : Type*} [Ring E] [Algebra ℝ E]

def posProj (H : E) := (1/2:ℝ) • (1+H)

theorem proj_sign {H : E} (h : H*H=1) :
    posProj H * H = posProj H ∧ H * posProj H = posProj H ∧ posProj H * posProj H = posProj H := by
  have p : posProj H * H = posProj H := by
    simp only [posProj,smul_mul_assoc,add_mul,one_mul,h]
    module
  have q : H * posProj H = posProj H := by
    simp only [posProj,mul_smul_comm,mul_add,mul_one,h]
    module
  refine ⟨p,q,?_⟩
  calc posProj H * posProj H = (1/2:ℝ) • (posProj H + posProj H*H) := by
         change posProj H * ((1/2:ℝ) • (1+H)) = _
         rw [mul_smul_comm,mul_add,mul_one]
       _ = posProj H := by rw [p]; module

theorem sandwich {P H G : E} (hPH : P*H=P) (hHP : H*P=P) (hPP : P*P=P)
    (t : ℝ) (anti : H*G+G*H=(2*t) • (1:E)) :
    P*G*P=t • P := by
  have eq := congrArg (fun K : E => P*K*P) anti
  dsimp only at eq
  rw [mul_add,add_mul,← mul_assoc P H G,hPH, mul_assoc P (G*H) P,
    mul_assoc G H P,hHP,← mul_assoc P G P,mul_smul_comm,mul_one,smul_mul_assoc,hPP] at eq
  have half := congrArg (fun L : E => (1/2:ℝ) • L) eq
  dsimp only at half
  calc P*G*P = (1/2:ℝ) • (P*G*P+P*G*P) := by module
       _ = _ := half.trans (by module)

theorem halfCompression (H G Z : E) (t : ℝ)
    (hH : H*H=1) (hZ : Z*Z=1) (hG : H*G+G*H=(2*t) • (1:E))
    (conj : Z*H*Z=H-(2*t) • G) :
    let P := posProj H
    (P*Z*P)*(P*Z*P) = (1-t^2) • P := by
  let P := posProj H
  obtain ⟨ph,hp,pp⟩ := proj_sign hH
  have pgp := sandwich ph hp pp t hG
  change (P*Z*P)*(P*Z*P)=_
  have z : Z*P*Z = P-t • G := by
    dsimp only [P,posProj]
    rw [mul_smul_comm,smul_mul_assoc,mul_add,mul_one,add_mul,hZ,conj]
    module
  have epp : P*P=P := pp
  calc (P*Z*P)*(P*Z*P) = P*Z*(P*P)*Z*P := by noncomm_ring
       _ = P*(Z*P*Z)*P := by rw [epp]; noncomm_ring
       _ = (1-t^2) • P := by
         rw [z,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,epp,epp]
         change P-t • (posProj H*G*posProj H) = _
         rw [pgp]; module

 
theorem quarterCompression (P A C T S Z : E) (a c : ℝ) (pp : P*P=P)
    (pa : P*A=P) (ap : A*P=P) (pc : P*C=P) (cp : C*P=P)
    (antiA : A*T+T*A=(2*a) • (1:E)) (antiC : C*S+S*C=(2*c) • (1:E))
    (zero : P*T*S*P=0) (hZ : Z*Z=1)
    (pDef : P=(1/4:ℝ) • ((1+A)*(1+C)))
    (conjA : Z*A*Z=A-(2*a) • T) (conjC : Z*C*Z=C-(2*c) • S) :
    (P*Z*P)*(P*Z*P)=(1-a^2-c^2) • P := by
  have pt := sandwich pa ap pp a antiA
  have ps := sandwich pc cp pp c antiC
  have zA : Z*(1+A)*Z=1+A-(2*a) • T := by rw [mul_add,mul_one,add_mul,hZ,conjA]; abel
  have zC : Z*(1+C)*Z=1+C-(2*c) • S := by rw [mul_add,mul_one,add_mul,hZ,conjC]; abel
  have z : Z*P*Z=(1/4:ℝ) • ((1+A-(2*a) • T)*(1+C-(2*c) • S)) := by
    rw [pDef,mul_smul_comm,smul_mul_assoc,← zA,← zC]
    congr 1
    calc Z*((1+A)*(1+C))*Z = Z*(1+A)*(Z*Z)*(1+C)*Z := by rw [hZ,mul_one]; noncomm_ring
         _ = (Z*(1+A)*Z)*(Z*(1+C)*Z) := by noncomm_ring
  have pre : P*(1+A-(2*a) • T) = P+P-(2*a) • (P*T) := by
    rw [mul_sub,mul_add,mul_one,pa,mul_smul_comm]
  have post : (1+C-(2*c) • S)*P=P+P-(2*c) • (S*P) := by
    rw [sub_mul,add_mul,one_mul,cp,smul_mul_assoc]
  calc (P*Z*P)*(P*Z*P) = P*Z*(P*P)*Z*P := by noncomm_ring
       _ = P*(Z*P*Z)*P := by rw [pp]; noncomm_ring
       _ = (1/4:ℝ) • ((P+P-(2*a) • (P*T))*(P+P-(2*c) • (S*P))) := by
          rw [z,mul_smul_comm,smul_mul_assoc,← pre,← post]; congr 1; noncomm_ring
       _ = _ := by
         simp only [mul_sub,sub_mul,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
           ← mul_assoc,pp,pt,ps,zero,smul_zero]
         module

variable {ι : Type*} [DecidableEq ι]
def series (s : Finset ι) (g : ι → E) (t : ι → ℝ) : E := ∑ i ∈ s, t i • g i

theorem seriesAnti (s : Finset ι) (g : ι → E) (t : ι → ℝ) (k : ι)
    (square : g k*g k=1) (off : ∀ i, i≠k → g i*g k+g k*g i=0) :
    series s g t * g k + g k * series s g t =
      (if k ∈ s then 2*t k else 0) • (1:E) := by
  unfold series
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  have term (i : ι) : t i • g i * g k + g k * (t i • g i) =
      if i=k then (2*t k) • (1:E) else 0 := by
    rw [smul_mul_assoc,mul_smul_comm,← smul_add]
    by_cases eq : i=k
    · subst i; rw [if_pos rfl,square]; module
    · rw [if_neg eq,off i eq,smul_zero]
  simp_rw [term]
  by_cases h : k∈s <;> simp [h]

theorem seriesSquare (s : Finset ι) (g : ι → E) (t : ι → ℝ)
    (square : ∀ i,g i*g i=1) (off : ∀ i k,i≠k → g i*g k+g k*g i=0) :
    series s g t * series s g t = (∑ i ∈ s,t i^2) • (1:E) := by
  induction s using Finset.induction_on with
  | empty => simp [series]
  | @insert k s hn ih =>
    have ant := seriesAnti s g t k (square k) (fun i => off i k)
    rw [if_neg hn,zero_smul] at ant
    have neg : g k*series s g t = -(series s g t*g k) := by
      calc g k*series s g t = -(series s g t*g k) + (series s g t*g k + g k*series s g t) := by abel
           _ = _ := by rw [ant,add_zero]
    have ins : series (insert k s) g t=t k • g k+series s g t := by simp [series,hn]
    rw [ins,add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
      mul_smul_comm,square k,neg,ih,Finset.sum_insert hn]
    module

theorem signedSeriesCompression (s : Finset ι) (g : ι → E) (t : ι → ℝ)
    (square : ∀ i,g i*g i=1) (off : ∀ i k,i≠k → g i*g k+g k*g i=0)
    (norm : ∑ i ∈ s,t i^2=1) (k : ι) (hk : k∈s) (Z : E) (zz : Z*Z=1)
    (conj : Z * series s g t * Z = series s g t -(2*t k) • g k) :
    let P := posProj (series s g t)
    (P*Z*P)*(P*Z*P)=(1-t k^2) • P := by
  have sq := seriesSquare s g t square off
  rw [norm,one_smul] at sq
  have anti := seriesAnti s g t k (square k) (fun i => off i k)
  rw [if_pos hk] at anti
  exact halfCompression _ _ _ _ sq zz anti conj

#print axioms halfCompression
#print axioms quarterCompression
#print axioms signedSeriesCompression
end FiniteRecords.Clifford
