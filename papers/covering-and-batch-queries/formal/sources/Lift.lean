import C01

/-! Unrestricted-cache correlation witness in the common
    straight-line circuit model. Signed expansion gives an alternate proof of
    the lifted Fourier witness without introducing a spectral transform. -/
namespace C01Lift
open C01

theorem gate_witness {n} {S : Wire (Cube n) → Prop} (cs : Closed S) (p : Wire (Cube n))
    {a b} (ha : S a) (hb : S b) {v} (hv : adjoin S (ba a b) v) :
    ∃ f, S f ∧ |bias (bx p v)| ≤ 2*|bias (bx p f)| := by
  rcases hv with hs | ⟨g,hg,rfl⟩
  · exact ⟨_,hs,by have := abs_nonneg (bias (bx p v)); omega⟩
  · let t := bx p g
    have h := gateBias t a b
    rw [← bx_assoc] at *
    change ∃ f, S f ∧ |bias (bx t (ba a b))| ≤ 2*|bias (bx p f)|
    by_contra! contra
    have h0 := contra g hg
    have h1 := contra (bx g a) (cs.xor hg ha)
    have h2 := contra (bx g b) (cs.xor hg hb)
    have h3 := contra (bx (bx g a) b) (cs.xor (cs.xor hg ha) hb)
    simp only [← bx_assoc] at h1 h2 h3
    change 2*|bias t| < _ at h0
    change 2*|bias (bx t a)| < _ at h1
    change 2*|bias (bx t b)| < _ at h2
    change 2*|bias (bx (bx t a) b)| < _ at h3
    have ar (w : Int) : -|w| ≤ w ∧ w ≤ |w| := ⟨neg_abs_le w, le_abs_self w⟩
    have aa := ar (bias t)
    have ab := ar (bias (bx t a))
    have ac := ar (bias (bx t b))
    have ad := ar (bias (bx (bx t a) b))
    rcases le_total 0 (bias (bx t (ba a b))) with hp | hn
    · rw [abs_of_nonneg hp] at h0 h1 h2 h3
      omega
    · rw [abs_of_nonpos hn] at h0 h1 h2 h3
      omega

theorem run_witness {n k} {S T : Wire (Cube n) → Prop} (cs : Closed S)
    (r : Run S k T) (p : Wire (Cube n)) {v} (hv : T v) :
    ∃ f, S f ∧ |bias (bx p v)| ≤ (2:Int)^k * |bias (bx p f)| := by
  induction r with
  | nil => exact ⟨v,hv,by simp⟩
  | @next S T k a b ha hb rr ih =>
    obtain ⟨g,hg,hcorr⟩ := ih (adjoinClosed cs _) hv
    obtain ⟨f,hf,hstep⟩ := gate_witness cs p ha hb hg
    refine ⟨f,hf,?_⟩
    have hn : (0:Int) ≤ 2^k := by positivity
    have hm := mul_le_mul_of_nonneg_left hstep hn
    rw [pow_succ]
    linarith only [hcorr,hm]

theorem bias_zero (n : Nat) : bias (zero : Wire (Cube n)) = 2^n := by
  change total n (fun _ => (1:Int)) = _
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,pow_succ]; linarith

theorem common_cache_witness {n k} (C : List (Wire (Cube n))) {q : Wire (Cube n)}
    (h : Can (withCache (Aff n) C) k q) :
    ∃ f, withCache (Aff n) C f ∧ (2:Int)^n ≤ (2:Int)^k * |bias (bx q f)| := by
  obtain ⟨T,r,tq⟩ := h
  obtain ⟨f,hf,hw⟩ := run_witness (cacheClosed (affClosed n) C) r q tq
  refine ⟨f,hf,?_⟩
  rw [bx_self] at hw
  rw [bias_zero,abs_of_nonneg (by positivity)] at hw
  exact hw

theorem parity_witness {n k} (C : List (Wire (Cube n))) {q : Wire (Cube n)}
    (h : Can (withCache (Aff n) C) k q) :
    ∃ a t, Aff n a ∧ (2:Int)^n ≤ (2:Int)^k * |bias (bx q (bx a (cacheParity C t)))| := by
  obtain ⟨f,hf,hw⟩ := common_cache_witness C h
  obtain ⟨a,t,ha,rfl⟩ := (span_iff (Aff n) C f).mp hf
  exact ⟨a,t,ha,hw⟩

def addMask : (m : Nat) → Cube m → Cube m → Cube m
  | 0, _, _ => ()
  | m+1, (b,s), (c,t) => (b ^^ c, addMask m s t)

theorem pair_xor (m : Nat) (s t : Cube m) :
    bx (pairQ m s) (pairQ m t) = pairQ m (addMask m s t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    funext ⟨h,j,x⟩
    have hx := congrFun (ih s t) x
    simp only [bx] at hx
    simp only [bx,pairQ,addMask]
    rw [← hx]
    cases b <;> cases c <;> cases h <;> cases j <;>
      cases pairQ m s x <;> cases pairQ m t x <;> rfl

theorem shifted_pair_coherence (m : Nat) (s t : Cube m) (a b : Wire (Cube (pairN m)))
    (ha : Aff _ a) (hb : Aff _ b) :
    (2:Int)^(active m (addMask m s t)) *
      |bias (bx (bx (pairQ m s) a) (bx (pairQ m t) b))| ≤ 2^(pairN m) := by
  rw [exchange,pair_xor]
  have hw := pairFourier m (addMask m s t) (bx a b) ((affClosed _).xor ha hb)
  have hh := mul_le_mul_of_nonneg_left hw
    (show (0:Int) ≤ 2^(active m (addMask m s t)) by positivity)
  rw [← pow_add, Nat.add_comm, pairCount] at hh
  exact hh

#print axioms parity_witness
#print axioms shifted_pair_coherence
#print axioms gate_witness
#print axioms common_cache_witness
end C01Lift
