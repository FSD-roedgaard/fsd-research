import Lift

/-! Fixed physical caches of feature parities plus arbitrary raw affine terms.
    The conclusion covers every AND budget, including arbitrary intervening
    nonlinear reuse, for every number of disjoint pairs. -/
namespace C02Feature
open C01 C01Lift

def FeatureLinear (m : Nat) (p : Wire (Cube (pairN m))) : Prop :=
  ∃ u a, Aff _ a ∧ p = bx (pairQ m u) a

theorem feature_zero (m : Nat) : FeatureLinear m zero := by
  refine ⟨origin m,zero,(affClosed _).nil,?_⟩
  rw [originQ, bx_zero]

theorem feature_xor {m : Nat} {p r : Wire (Cube (pairN m))}
    (hp : FeatureLinear m p) (hr : FeatureLinear m r) : FeatureLinear m (bx p r) := by
  obtain ⟨u,a,ha,rfl⟩ := hp
  obtain ⟨v,b,hb,rfl⟩ := hr
  exact ⟨addMask m u v,bx a b,(affClosed _).xor ha hb,
    (exchange ..).trans (by rw [pair_xor])⟩

theorem parity_feature {m : Nat} (C : List (Wire (Cube (pairN m))))
    (hC : ∀ p ∈ C, FeatureLinear m p) (t : Cube C.length) : FeatureLinear m (cacheParity C t) := by
  induction C with
  | nil => exact feature_zero m
  | cons p C ih =>
    obtain ⟨b,t⟩ := t
    have hc := ih (fun z hz => hC z (by simp [hz])) t
    cases b with
    | false => exact hc
    | true => exact feature_xor hc (hC p (by simp))

/-- Forward direction records the selected physical parity and its precise
    feature mask and proves the Hamming-distance bound. -/
theorem distance_witness {m k : Nat} (C : List (Wire (Cube (pairN m))))
    (hC : ∀ p ∈ C, FeatureLinear m p) (s : Cube m)
    (on : Can (withCache (Aff _) C) k (pairQ m s)) :
    ∃ t u b, Aff _ b ∧ cacheParity C t = bx (pairQ m u) b ∧
      active m (addMask m s u) ≤ k := by
  obtain ⟨a,t,ha,hw⟩ := parity_witness C on
  obtain ⟨u,b,hb,he⟩ := parity_feature C hC t
  refine ⟨t,u,b,hb,he,?_⟩
  let D := active m (addMask m s u)
  let B := |bias (bx (pairQ m s) (bx a (cacheParity C t)))|
  have hu := shifted_pair_coherence m s u a b ha hb
  have eqn : bx (pairQ m s) (bx a (cacheParity C t)) =
      bx (bx (pairQ m s) a) (bx (pairQ m u) b) := by
    rw [he,bx_assoc]
  change (2:Int)^(pairN m) ≤ 2^k * B at hw
  have upper : (2:Int)^D * B ≤ 2^(pairN m) := by simpa [D,B,eqn] using hu
  by_contra! hh
  have hg : (2:Int)^k < 2^D := (pow_lt_pow_right₀ (by decide : (1:Int)<2)) hh
  have bp : 0 < B := by
    have pp : (0:Int) < 2^(pairN m) := by positivity
    have pk : (0:Int) < 2^k := by positivity
    have hn : 0 ≤ B := abs_nonneg _
    by_contra! h
    have z : B=0 := by omega
    simp [z] at hw
    omega
  have hlt := mul_lt_mul_of_pos_right hg bp
  omega

theorem simulate_final {n k : Nat} (C : List (Wire (Cube n))) (q : Wire (Cube n))
    (t : Cube C.length) (h : Can (Aff n) k (bx q (cacheParity C t))) :
    Can (withCache (Aff n) C) k q := by
  have inc {f} (hf : Aff n f) : withCache (Aff n) C f := by
    clear h t
    induction C with
    | nil => exact hf
    | cons p C ih => exact Or.inl ih
  obtain ⟨T,r,tq⟩ := h
  obtain ⟨U,ru,sub⟩ := runSim r (fun _ h => inc h)
  have cp : withCache (Aff _) C (cacheParity C t) :=
    (span_iff _ _ _).2 ⟨zero,t,(affClosed _).nil,(bx_zero _).symm⟩
  have out := (runClosed ru (cacheClosed (affClosed _) C)).xor (sub _ tq) (carry ru cp)
  rw [bx_assoc,bx_self,bx_comm,bx_zero] at out
  exact ⟨_,ru,out⟩

/-- Operational equivalence: same physical bits, all k, selected parity only
    at the final XOR; no restriction on online intermediate wire reuse. -/
theorem all_gates_elimination {m k : Nat} (C : List (Wire (Cube (pairN m))))
    (hC : ∀ p ∈ C, FeatureLinear m p) (s : Cube m) :
    Budget (withCache (Aff _) C) k (pairQ m s) ↔
    ∃ t, Budget (Aff _) k (bx (pairQ m s) (cacheParity C t)) := by
  constructor
  · rintro ⟨j,hj,on⟩
    obtain ⟨t,u,b,hb,he,hd⟩ := distance_witness C hC s on
    refine ⟨t,_,hd.trans hj,?_⟩
    have rr := freeShift (affClosed _) (pairCan m (addMask m s u)) hb
    rw [he, ← bx_assoc,pair_xor,bx_comm]
    exact rr
  · rintro ⟨t,j,hj,raw⟩
    exact ⟨j,hj,simulate_final C _ t raw⟩

#print axioms all_gates_elimination
#print axioms distance_witness
end C02Feature
