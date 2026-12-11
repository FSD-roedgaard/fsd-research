import CompileLift
import DirectSum
import Mathlib.FieldTheory.Finite.GaloisField

namespace C04LiftRows
open C01 C03Rate HammingUpper Finset
open scoped BigOperators
noncomputable section

theorem pad_all (n : ℕ) : optimum n 0 ≤ n := by
  classical
  apply minimal (C03Compile.compile (fun i j : Fin n => if i=j then 1 else 0) ?_)
  intro w
  refine ⟨w,∅,by simp,?_⟩
  intro i
  simp [Finset.sum_ite_eq', mul_ite]

theorem pad_saving {N m k r : ℕ} (h : N≤m) (save : optimum N k + r ≤ N) :
    optimum m k + r ≤ m := by
  have add := subadditive N (m-N) k 0
  rw [show N+(m-N)=m by omega,Nat.add_zero] at add
  have extra := pad_all (m-N)
  omega

def evec (n : ℕ) (i : Fin n) : Fin n → F := Pi.single i 1

theorem good_syndrome {n b k : ℕ} (G : Fin b → Fin n → F) (cov : C03Compile.Covers G k) :
    let W := Submodule.span F (Set.range G)
    ∀ y : ((Fin n → F) ⧸ W),
      ∃ S : Finset (Fin n), S.card ≤ k ∧ ∑ i ∈ S, W.mkQ (evec n i) = y := by
  classical
  dsimp only
  let W := Submodule.span F (Set.range G)
  intro y
  obtain ⟨w,rfl⟩ := W.mkQ_surjective y
  obtain ⟨a,S,sk,eqn⟩ := cov w
  refine ⟨S,sk,?_⟩
  let center := ∑ j : Fin b, a j • G j
  have mem : center ∈ W := Submodule.sum_mem W (fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩))
  have orig : w = center + ∑ i ∈ S, evec n i := by
    funext i
    rw [eqn i]
    simp [center,evec,Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq']
  have ck : W.mkQ center = 0 := (Submodule.Quotient.mk_eq_zero (p:=W)).mpr mem
  rw [orig,map_add,ck,zero_add,map_sum]

theorem lift_rows {n b k t m : ℕ} (G : Fin b → Fin n → F) (cov : C03Compile.Covers G k)
    (tn : 0<t) (len : n+k≤2^t) (fits : (n+k)*2^t ≤ m) :
    optimum m k + (n-b) + k*t ≤ m := by
  classical
  let W := Submodule.span F (Set.range G)
  let A := (Fin n → F) ⧸ W
  let K := GaloisField 2 t
  letI : Fintype K := Fintype.ofFinite K
  have kc : Fintype.card K = 2^t := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 t tn.ne'
  have kd : Module.finrank F K = t := GaloisField.finrank 2 tn.ne'
  have embSz : Fintype.card (Fin n ⊕ Fin k) ≤ Fintype.card K := by simpa [kc] using len
  let f := Classical.choice (Fin.nonempty_embedding_iff.mpr embSz)
  let loc := (Fintype.equivFin (Fin n ⊕ Fin k)).toEmbedding.trans
    (f.trans (Fintype.equivFin K).symm.toEmbedding)
  let cols (i : Fin n) : A := W.mkQ (evec n i)
  have fr := C03PhysicalLift.compile_lift_dimensions cols loc (good_syndrome G cov)
  simp only [Fintype.card_fin,kc,kd] at fr
  have base := minimal fr
  have dim := W.finrank_quotient_add_finrank
  have ambient : Module.finrank F (Fin n → F) = n := by simp
  rw [ambient] at dim
  have spanb : Module.finrank F W ≤ b := by
    refine (finrank_span_le_card (R:=F) (Set.range G)).trans ?_
    change (Set.range G).toFinset.card ≤ b
    simpa only [Set.toFinset_range, Finset.card_univ, Fintype.card_fin] using (Finset.card_image_le (f:=G) (s:=Finset.univ))
  have brank : n-b ≤ Module.finrank F A := by dsimp only [A]; omega
  have uT : t ≤ 2^t := (Nat.lt_two_pow_self (n:=t)).le
  have nge : n ≤ n*2^t := Nat.le_mul_of_pos_right n (by positivity)
  have rle : Module.finrank F A + k*t ≤ (n+k)*2^t := by
    dsimp only [A]
    have q := Nat.mul_le_mul_left k uT
    rw [Nat.add_mul]
    omega
  have initial : optimum ((n+k)*2^t) k + (n-b+k*t) ≤ (n+k)*2^t := by omega
  have endp := pad_saving fits initial
  omega

#print axioms pad_all
#print axioms good_syndrome
#print axioms lift_rows
end
end C04LiftRows
