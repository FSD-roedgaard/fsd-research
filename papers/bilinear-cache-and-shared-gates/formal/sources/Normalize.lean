import Chain

/-! Every ordinary C01 straight-line circuit is either a sum of products of
initial affine wires, or admits the strict fresh-dependency decomposition. -/
namespace C03Normalize
open C01 C01Lift C02Quadratic C02Feature C03Chain

inductive Flat {X} (S : Wire X → Prop) : Nat → Wire X → Prop
  | base {f} : S f → Flat S 0 f
  | add {t a b f} : S a → S b → Flat S t f → Flat S (t+1) (bx (ba a b) f)

theorem raw_product {X} {S : Wire X → Prop} (cs : Closed S)
    {a b} (ha : S a) (hb : S b) : Can S 1 (ba a b) := by
  apply (one_gate_form cs _).2
  exact Or.inr ⟨a,b,zero,ha,hb,cs.nil,(bx_zero _).symm⟩

theorem flat_can {X} {S : Wire X → Prop} (cs : Closed S)
    {j q} (flat : Flat S j q) : Can S j q := by
  induction flat with
  | base hf => exact (zero_can ..).2 hf
  | add ha hb _ ih => simpa [Nat.add_comm] using canXor cs (raw_product cs ha hb) ih

theorem flat_quadratic {n j q} (flat : Flat (Aff n) j q) : Quadratic n q := by
  induction flat with
  | base hf => exact quad_aff hf
  | add ha hb _ ih => exact quad_xor (quad_product ha hb) ih

inductive Exposed {X} (S : Wire X → Prop) (z : Wire X) : Nat → Wire X → Prop
  | terminal {s u v tail} : S u → S v → Can (adjoin S z) s tail →
      Exposed S z (s+1) (bx (ba (bx u z) v) tail)

theorem exposed_add {X} {S : Wire X → Prop} (cs : Closed S) {z : Wire X}
    {j q a b} (e : Exposed S z j q) (ha : adjoin S z a) (hb : adjoin S z b) :
    Exposed S z (j+1) (bx (ba a b) q) := by
  cases e with
  | @terminal s u v t hu hv ht =>
    have extra := canXor (adjoinClosed cs z) ht (raw_product (adjoinClosed cs z) ha hb)
    have eqn : bx (ba a b) (bx (ba (bx u z) v) t) = bx (ba (bx u z) v) (bx t (ba a b)) := by
      rw [bx_comm (ba a b),bx_assoc]
    rw [eqn]
    exact Exposed.terminal hu hv extra

theorem tag_decomp {X} {S : Wire X → Prop} {z g} (hg : adjoin S z g) :
    ∃ w, S w ∧ ∃ c, g = tag z c w := by
  rcases hg with hs | ⟨w,hw,rfl⟩
  · exact ⟨g,hs,false,rfl⟩
  · exact ⟨w,hw,true,rfl⟩

theorem flat_pull {X} {S : Wire X → Prop} (cs : Closed S) (z : Wire X)
    {j q} (f : Flat (adjoin S z) j q) :
    (∃ t, Flat S j t ∧ ∃ c, q = tag z c t) ∨ Exposed S z j q := by
  induction f with
  | base hf =>
    obtain ⟨u,hu,c,e⟩ := tag_decomp hf
    exact Or.inl ⟨u,Flat.base hu,c,e⟩
  | @add j a b q ha hb hq ih =>
    rcases ih with ⟨t,ht,c,eq⟩ | ex
    · obtain ⟨u,hu,i,ea⟩ := tag_decomp ha
      obtain ⟨v,hv,jj,eb⟩ := tag_decomp hb
      have tail := flat_can (adjoinClosed cs z) hq
      cases i <;> cases jj
      · refine Or.inl ⟨bx (ba u v) t,Flat.add hu hv ht,c,?_⟩
        rw [ea,eb,eq]
        cases c <;> simp [tag,bx_assoc]
      · refine Or.inr ?_
        rw [ea,eb]
        have swap : ba (tag z false u) (tag z true v) = ba (bx v z) u := by
          funext x; exact Bool.and_comm _ _
        rw [swap]
        exact Exposed.terminal hv hu tail
      · rw [ea,eb]
        exact Or.inr (Exposed.terminal hu hv tail)
      · rw [ea,eb]
        change _ ∨ Exposed S z _ (bx (ba (bx u z) (bx v z)) q)
        rw [both_tagged,bx_assoc]
        exact Or.inr (Exposed.terminal hu (cs.xor hu hv)
          (freeShift (adjoinClosed cs z) tail (Or.inr ⟨u,hu,rfl⟩)))
    · exact Or.inr (exposed_add cs ex ha hb)

theorem normalizes_run {n k S T q} (cs : Closed S) (run : @Run (Cube n) S k T) (hq : T q) :
    ∃ j ≤ k, Flat S j q ∨ Chain S j q := by
  induction run with
  | nil => exact ⟨0,by omega,Or.inl (Flat.base hq)⟩
  | @next S T k a b ha hb _ ih =>
    obtain ⟨j,hj,flat | chain⟩ := ih (adjoinClosed cs _) hq
    · rcases flat_pull cs _ flat with ⟨g,hg,c,eq⟩ | ex
      · cases c
        · exact ⟨j,by omega,Or.inl (by simpa [eq,tag] using hg)⟩
        · refine ⟨j+1,by omega,Or.inl ?_⟩
          rw [eq]
          change Flat S (j+1) (bx g (ba a b))
          rw [bx_comm]
          exact Flat.add ha hb hg
      · cases ex with
        | @terminal s u v tail hu hv rest =>
          exact ⟨s+2,by omega,Or.inr (by simpa using Chain.terminal (Run.nil _) ha hb hu hv rest)⟩
    · cases chain with
      | @terminal l s T' aa bb u v tail pre haa hbb hu hv rr =>
        have newrun := Run.next ha hb pre
        refine ⟨(l+1)+s+2,by omega,Or.inr ?_⟩
        exact Chain.terminal newrun haa hbb hu hv rr

theorem normalizes {n k S q} (cs : Closed S) (can : @Can (Cube n) S k q) :
    ∃ j ≤ k, Flat S j q ∨ Chain S j q := by
  obtain ⟨T,run,hq⟩ := can
  exact normalizes_run cs run hq

theorem chain_strict_witness {n k S q} (cs : Closed S) (ch : @Chain n S k q) :
    ∃ f, S f ∧ 4*(2:Int)^n ≤ 3*2^k * |bias (bx q f)| := by
  cases ch with
  | @terminal l s T a b u v tail pre ha hb hu hv rest =>
    let q := bx (ba (bx u (ba a b)) v) tail
    have ⟨f,hf,hw⟩ := chain_witness _ _ cs pre ha hb hu hv rest q
    change |bias (bx q q)| ≤ _ at hw
    rw [bx_self,bias_zero,abs_of_nonneg (by positivity)] at hw
    refine ⟨f,hf,?_⟩
    rw [pow_add (2:Int) (l+s) 2]
    change _ ≤ _ * |bias (bx q f)|
    nlinarith only [hw]

theorem nonquadratic_strict_witness {n k} (q : Wire (Cube n))
    (hq : ¬ Quadratic n q) (run : Can (Aff n) k q) :
    ∃ a, Aff n a ∧ 4*(2:Int)^n ≤ 3*2^k*|bias (bx q a)| := by
  obtain ⟨j,hj,flat | ch⟩ := normalizes (affClosed n) run
  · exact (hq (flat_quadratic flat)).elim
  · obtain ⟨a,ha,h⟩ := chain_strict_witness (affClosed n) ch
    refine ⟨a,ha,h.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1:Int) ≤ 2) hj) (by decide))
      (abs_nonneg _)

/-- Every nonquadratic bent function on 2d bits requires at least d+1 AND gates.
The hypothesis quantifies the exact normalized Walsh magnitudes via integer bias. -/
theorem nonquadratic_bent_lower {d k} (q : Wire (Cube (d+d)))
    (hq : ¬ Quadratic (d+d) q)
    (bent : ∀ a, Aff (d+d) a → |bias (bx q a)| = (2:Int)^d)
    (can : Can (Aff (d+d)) k q) : d+1 ≤ k := by
  obtain ⟨a,ha,h⟩ := nonquadratic_strict_witness q hq can
  rw [bent a ha, pow_add] at h
  by_contra! no
  have small := pow_le_pow_right₀ (a:= (2:Int)) (by decide) (show k≤d by omega)
  have upper := mul_le_mul_of_nonneg_right small (show (0:Int)≤2^d by positivity)
  have pos : (0:Int)<2^d * 2^d := by positivity
  nlinarith only [upper,pos,h]

/-- Granularity doubles the previous unconditioned affine-correlation witness
for every high-degree Boolean function, including arbitrary n and k. -/
theorem nonquadratic_dyadic_witness {n k} (q : Wire (Cube n))
    (hq : ¬ Quadratic n q) (run : Can (Aff n) k q) :
    ∃ a, Aff n a ∧ 2*(2:Int)^n ≤ 2^k*|bias (bx q a)| := by
  obtain ⟨a,ha,h⟩ := nonquadratic_strict_witness q hq run
  refine ⟨a,ha,?_⟩
  have hp : (0:Int)<2^n := by positivity
  by_cases hkn : k ≤ n
  · have shifted := freeShift (affClosed n) run ha
    rw [bx_comm a q] at shifted
    have hd := circuit_divisibility (j:=n-k) shifted (by omega)
    have hab : (2:Int)^(n-k) ∣ |bias (bx q a)| := by
      rcases le_total 0 (bias (bx q a)) with pos | neg
      · simpa [abs_of_nonneg pos] using hd
      · simpa [abs_of_nonpos neg] using (dvd_neg.mpr hd)
    obtain ⟨z,hz⟩ := hab
    have powid : (2:Int)^k*2^(n-k) = 2^n := by
      rw [←pow_add,show k+(n-k)=n by omega]
    have ez : (2:Int)^k * |bias (bx q a)| = 2^n * z := by
      rw [hz,←mul_assoc,powid]
    have hh : 4*(2:Int)^n ≤ 3*(2^n*z) := by
      rw [←ez]; linarith only [h]
    have zpos : 2 ≤ z := by
      by_contra! no
      have upper := mul_le_mul_of_nonneg_left (show z≤1 by omega) hp.le
      nlinarith only [hh,upper,hp]
    rw [ez]
    nlinarith only [mul_le_mul_of_nonneg_left zpos hp.le]
  · have nz : |bias (bx q a)| ≠ 0 := by
      intro eq; rw [eq,mul_zero] at h; omega
    have pone : 1 ≤ |bias (bx q a)| := by have := abs_nonneg (bias (bx q a)); omega
    calc
      _ = (2:Int)^(n+1) := by rw [pow_succ,mul_comm]
      _ ≤ (2:Int)^k := pow_le_pow_right₀ (by decide) (by omega)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left pone (show (0:Int)≤2^k by positivity)

#print axioms nonquadratic_dyadic_witness
#print axioms normalizes
#print axioms nonquadratic_strict_witness
#print axioms nonquadratic_bent_lower
end C03Normalize
