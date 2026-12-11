import CliffordSlide
import Mathlib.Data.Matrix.Block

noncomputable section
open Matrix FiniteRecords
namespace WordDecisions
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

structure CliffordFamily (r : ℕ) where
  space : Type
  [finite : Fintype space]
  [dec : DecidableEq space]
  [inh : Nonempty space]
  obs : Fin r → Mat space
  herm : ∀ i, (obs i).IsHermitian
  inv : ∀ i, obs i * obs i=1
  anti : ∀ i j, i≠j → obs i*obs j+obs j*obs i=0
  traceless : ∀ i, mass (obs i)=0
attribute [instance] CliffordFamily.finite CliffordFamily.dec CliffordFamily.inh

variable {H : Type} [Fintype H] [DecidableEq H]

def raiseOp (A : Mat H) : Mat (H ⊕ H) := fromBlocks A 0 0 (-A)
def exchange (H : Type) [Fintype H] [DecidableEq H] : Mat (H ⊕ H) := fromBlocks 0 1 1 0

theorem raiseHerm {A : Mat H} (ha : A.IsHermitian) : (raiseOp A).IsHermitian := by
  change (raiseOp A)ᴴ=_
  simp [raiseOp, Matrix.fromBlocks_conjTranspose,ha.eq]
theorem exchangeHerm : (exchange H).IsHermitian := by
  change (exchange H)ᴴ=_
  simp [exchange,Matrix.fromBlocks_conjTranspose]
theorem raiseInvolution {A : Mat H} (ha : A*A=1) : raiseOp A * raiseOp A=1 := by
  simp [raiseOp,Matrix.fromBlocks_multiply,ha,Matrix.fromBlocks_one]
theorem exchangeInvolution : exchange H * exchange H = 1 := by
  simp [exchange,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
theorem raiseAnti {A B : Mat H} (h : A*B+B*A=0) :
    raiseOp A*raiseOp B+raiseOp B*raiseOp A=0 := by
  simp [raiseOp,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,h,Matrix.fromBlocks_zero]
theorem exchangeAnti (A : Mat H) : exchange H*raiseOp A+raiseOp A*exchange H=0 := by
  simp [raiseOp,exchange,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,Matrix.fromBlocks_zero]

theorem blocksTrace (A B C D : Mat H) : trace (fromBlocks A B C D)=trace A+trace D := by
  simp only [trace,Fintype.sum_sum_type]
  rfl
theorem raiseTrace (A : Mat H) : mass (raiseOp A)=0 := by
  simp [mass,ev,raiseOp,blocksTrace,trace_neg]
theorem exchangeTrace : mass (exchange H)=0 := by
  simp [mass,ev,exchange,blocksTrace]

def cliff0 : CliffordFamily 0 where
  space := Unit
  obs := by intro i; exact i.elim0
  herm := by intro i; exact i.elim0
  inv := by intro i; exact i.elim0
  anti := by intro i; exact i.elim0
  traceless := by intro i; exact i.elim0

def extendFamily {r : ℕ} (F : CliffordFamily r) : CliffordFamily (r+1) where
  space := F.space ⊕ F.space
  obs := Fin.cases (exchange F.space) (fun i => raiseOp (F.obs i))
  herm := by intro i; induction i using Fin.cases with
             | zero => exact exchangeHerm
             | succ i => exact raiseHerm (F.herm i)
  inv := by intro i; induction i using Fin.cases with
            | zero => exact exchangeInvolution
            | succ i => exact raiseInvolution (F.inv i)
  anti := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact False.elim (h rfl)
      | succ j => exact exchangeAnti _
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        change raiseOp (F.obs i)*exchange F.space + exchange F.space*raiseOp (F.obs i)=0
        rw [add_comm,exchangeAnti]
      | succ j => exact raiseAnti (F.anti i j (fun h' => h (congrArg Fin.succ h')))
  traceless := by intro i; induction i using Fin.cases with
                  | zero => exact exchangeTrace
                  | succ i => exact raiseTrace (F.obs i)

 
def explicitFamily : (r : ℕ) → CliffordFamily r
  | 0 => cliff0
  | r+1 => extendFamily (explicitFamily r)

variable {X : Type*} [Fintype X]

 
theorem exactBall {r : ℕ} (s : Fin (r+1) → X → ℝ) (g : Fin r → ℝ)
    (bal : ∀ i, ∑ x, s i x = 0)
    (sgn : ∀ i x, (s i x)^2=1)
    (orth : ∀ i j, ∑ x, s i x*s j x = if i=j then (Fintype.card X : ℝ) else 0)
    (hg : ∀ i,0≤g i) (hball : ∑ i,g i^2≤1) (hn : 0<(Fintype.card X : ℝ)) :
    let F := explicitFamily (r+1)
    ∃ A : X → Mat F.space, physical A ∧ reaches (fun i => s i.succ) A g ∧
    (∃ P : POVM X F.space, (∑ x,ev (P.effect x) (A x))=2/(Fintype.card X : ℝ)) ∧
    ∀ P : POVM X F.space, (∑ x,ev (P.effect x) (A x))≤2/(Fintype.card X : ℝ) := by
  let F := explicitFamily (r+1)
  let t : Fin (r+1) → ℝ := Fin.cases (Real.sqrt (1-∑ i,g i^2)) g
  have ht (i : Fin (r+1)) : 0≤t i := by
    induction i using Fin.cases with
    | zero => exact Real.sqrt_nonneg _
    | succ i => exact hg i
  have hnorm : ∑ i,t i^2=1 := by
    rw [Fin.sum_univ_succ]
    simp only [t,Fin.cases_zero,Fin.cases_succ,Real.sq_sqrt (sub_nonneg.mpr hball)]
    ring
  have hd : 0<mass (1:Mat F.space) := by
    simpa [mass,ev,trace_one] using (Nat.cast_pos.mpr (Fintype.card_pos (α:=F.space)) : (0:ℝ) < Fintype.card F.space)
  obtain ⟨A,ha,hb,p,q⟩ := exactSphere s t F.obs bal sgn orth ht hnorm F.herm F.inv F.anti F.traceless hn hd
  exact ⟨A,ha,fun i => hb i.succ,p,q⟩

#print axioms exactBall
end WordDecisions
