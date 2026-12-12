import EntropyLimit

/-! The original C01.Run model implements the same full-cube program after
introducing independent formal coordinates for all actual bank wires. -/
namespace C06Limit
open C01 Capacity Finset
open scoped Classical
noncomputable section

def raw : (m : ℕ) → Word (2*m) → Cube (pairN m)
  | 0,_ => ()
  | m+1,(x,y,w) => (x,y,raw m w)

def mask : (m : ℕ) → Word m → Cube m
  | 0,_ => ()
  | m+1,(b,c) => (b,mask m c)

def bank {X : Type} : (C : List (Wire X)) → X → Word C.length
  | [], _ => ()
  | f::C, x => (f x,bank C x)

theorem plus_sign (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem target (m : ℕ) (c : Word m) (x : Word (2*m)) :
    sign (pairQ m (mask m c) (raw m x)) = phase m c x := by
  induction m with
  | zero => simp [mask,raw,pairQ,phase,sign]
  | succ m ih =>
    obtain ⟨b,c⟩:=c
    obtain ⟨x,y,z⟩:=x
    simp only [mask,raw,pairQ,phase,plus_sign,ih]

theorem aff_raw {m : ℕ} (f : Wire (Cube (pairN m))) (hf : Aff _ f) :
    ∃ (a : Word (2*m)) (d : ℝ), ∀ x, sign (f (raw m x)) = d * chi (2*m) a x := by
  induction m with
  | zero => exact ⟨(),sign (f ()),fun x => by simp [raw,chi]⟩
  | succ m ih =>
    obtain ⟨u,g,⟨v,h,hh,eg⟩,ef⟩:=hf
    obtain ⟨a,d,rep⟩:=ih h hh
    refine ⟨(u,v,a),d,?_⟩
    rintro ⟨x,y,z⟩
    simp only [raw,ef,eg,plus_sign,rep]
    change _ = d * (sign (u && x) * (sign (v && y) * chi (2*m) a z))
    ring

theorem on_graph {m : ℕ} (C : List (Wire (Cube (pairN m))))
    (f : Wire (Cube (pairN m))) (hf : withCache (Aff _) C f) :
    ∃ g, affine (joint (2*m) C.length) g ∧
        ∀ x, g (x,bank C (raw m x)) = f (raw m x) := by
  induction C generalizing f with
  | nil =>
    obtain ⟨a,d,h⟩:=aff_raw f hf
    refine ⟨fun z => f (raw m z.1),⟨(a,()),d,?_⟩,fun _ => rfl⟩
    rintro ⟨x,u⟩
    simpa [joint,chi] using h x
  | cons w C ih =>
    rcases hf with hf|⟨p,hp,rfl⟩
    · obtain ⟨g,⟨⟨a,v⟩,d,hg⟩,eval⟩:=ih f hf
      refine ⟨fun z => g (z.1,z.2.2),⟨(a,false,v),d,?_⟩,?_⟩
      · rintro ⟨x,b,z⟩
        simpa [joint,chi,sign] using hg (x,z)
      · intro x
        simpa only [bank] using eval x
    · obtain ⟨g,⟨⟨a,v⟩,d,hg⟩,eval⟩:=ih p hp
      refine ⟨fun z => g (z.1,z.2.2) ^^ z.2.1,⟨(a,true,v),d,?_⟩,?_⟩
      · rintro ⟨x,b,z⟩
        rw [plus_sign,hg]
        simp only [joint,List.length_cons,chi,Bool.true_and]
        ring
      · intro x
        simp only [bank,bx,eval]

theorem simulate {X Y Z : Type} (rawX : Y → X) (input : Y → Z)
    {S T : Wire X → Prop} {U : Wire Z → Prop} {k : ℕ}
    (p : Run S k T)
    (avail : ∀ f, S f → ∃ g, U g ∧ ∀ y, g (input y) = f (rawX y))
    {f} (done : T f) :
    ∃ g, Program U k g ∧ ∀ y, g (input y) = f (rawX y) := by
  induction p generalizing U with
  | nil =>
    obtain ⟨g,hg,eq⟩:=avail f done
    exact ⟨g,.done hg,eq⟩
  | @next S T k a b ha hb tail ih =>
    obtain ⟨a',ha',ea⟩:=avail a ha
    obtain ⟨b',hb',eb⟩:=avail b hb
    have newAvail : ∀ f, adjoin S (ba a b) f →
        ∃ g, addWire U (andGate a' b') g ∧ ∀ y, g (input y) = f (rawX y) := by
      rintro h (hh|⟨u,hu,rfl⟩)
      · obtain ⟨v,hv,ev⟩:=avail h hh
        exact ⟨v,Or.inl hv,ev⟩
      · obtain ⟨v,hv,ev⟩:=avail u hu
        refine ⟨Capacity.xor v (andGate a' b'),Or.inr ⟨v,hv,rfl⟩,?_⟩
        intro y
        simp only [Capacity.xor,bx,andGate,ba,ea,eb,ev]
    obtain ⟨g,hg,eg⟩:=ih newAvail done
    exact ⟨g,.gate ha' hb' hg,eg⟩

theorem compile_one {m k : ℕ} (C : List (Wire (Cube (pairN m))))
    (c : Word m) (prog : Budget (withCache (Aff _) C) k (pairQ m (mask m c))) :
    ∃ (j:ℕ) (g : Word (2*m) × Word C.length → Bool),
      j ≤ k ∧ Program (affine (joint (2*m) C.length)) j g ∧
      Capacity.bias m C.length (fun x => bank C (raw m x)) c g = 1 := by
  obtain ⟨j,hj,T,p,hf⟩:=prog
  obtain ⟨g,hg,eval⟩:=simulate (raw m) (fun x => (x,bank C (raw m x)))
    p (on_graph C) hf
  refine ⟨j,g,hj,hg,?_⟩
  have eqn : ∀ x, phase m c x * sign (g (x,bank C (raw m x))) = 1 := by
    intro x
    rw [eval,←target]
    cases pairQ m (mask m c) (raw m x) <;> norm_num [sign]
  have nz : (Fintype.card (Word (2*m)):ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Capacity.bias,avg,eqn,nz]

theorem bridge (op : ∀ (m : ℕ) (r : ℝ), 1 ≤ r → TransformBound m r) :
    FiniteMoment := by
  intro m k r hr
  obtain ⟨C,hC,works⟩:=C03Rate.attains m k
  choose d g le run good using
    (fun c : Word m => compile_one C c (works (mask m c)))
  have ub:=bank_of_transform (fun x => bank C (raw m x)) d g run hr (op m r hr)
  simp only [good,one_pow,Real.one_rpow,mul_one,hC] at ub
  have zpos : 0 ≤ (4:ℝ)^(1-r) := by positivity
  have zle : (4:ℝ)^(1-r) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have lo : (∑ _c : Word m, ((4:ℝ)^(1-r))^k) ≤
      ∑ c, ((4:ℝ)^(1-r))^(d c) :=
    sum_le_sum fun c _ => pow_le_pow_of_le_one zpos zle (le c)
  simpa [cardWord] using lo.trans ub

theorem closed (op : ∀ (m : ℕ) (r : ℝ), 1 ≤ r → TransformBound m r)
    (a : ℝ) (ha : 0≤a) (hu : a≤1/2) :
    C04Rate.rate a ha = C04AnalyticUpper.ent a / Real.log 2 :=
  from_moment (bridge op) a ha hu

open Real Filter
open scoped Topology

/-- Binary entropy in bits. Lean uses log 0 = 0. -/
def binaryEntropy (a : ℝ) := -(a*log a+(1-a)*log (1-a))/log 2

theorem capacity (op : ∀ (m : ℕ) (r : ℝ), 1 ≤ r → TransformBound m r)
    (a : ℝ) (ha : 0≤a) (hu : a≤1/2) :
    C04Rate.rate a ha = 1-binaryEntropy a := by
  rw [closed op a ha hu]
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  by_cases hz : a=0
  · subst a
    simp [C04AnalyticUpper.ent,binaryEntropy,h2.ne']
  have hp : 0<1-a := by linarith
  unfold C04AnalyticUpper.ent binaryEntropy
  rw [log_mul (by norm_num) hz, log_mul (by norm_num) hp.ne']
  field_simp [h2.ne']
  ring

theorem capacity_limit (op : ∀ (m : ℕ) (r : ℝ), 1 ≤ r → TransformBound m r)
    (a : ℝ) (ha : 0≤a) (hu : a≤1/2) :
    Tendsto (fun m : ℕ => C03Dense.used a m / m) atTop (𝓝 (1-binaryEntropy a)) := by
  rw [←capacity op a ha hu]
  exact C04Rate.rate_limit a ha

#print axioms compile_one
#print axioms bridge
#print axioms closed
#print axioms capacity
#print axioms capacity_limit
end
end C06Limit
