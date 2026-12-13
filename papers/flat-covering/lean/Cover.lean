import Law
/-!
Finite weighted covering by a single draw. A candidate t succeeds for a random
hash m if F t m. The first and second inclusion estimates have the rank form
p and p² b^{r(t,t')}, respectively. A positive rank requires a match between
a pair of projections of candidates. No independence of the hit events.
All expectations can be instantiated by H03.fromList.
-/
namespace H05
open H03
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A M T J Y : Type}

def ind (P : Prop) : K := if P then 1 else 0

theorem indnonneg (P : Prop) : (0:K) ≤ ind P := by
  unfold ind
  split <;> simp

theorem mulEv (q : Law T K) (f : T → K) (c : K) :
    q.ev (fun x => c * f x) = c * q.ev f := by
  rw [mul_comm c (q.ev _), ← q.lin.times]
  apply congrArg q.ev
  funext
  exact mul_comm _ _

def total (l : List J) (f : J → K) : K := weigh (fun _ => 1) l f

theorem totalmono (l : List J) {f g : J → K} (h : ∀ j, f j ≤ g j) :
    total l f ≤ total l g := weigh_mono _ _ (fun _ => zero_lt_one) h

theorem term_le (l : List J) (f : J → K) (h : ∀ j, 0 ≤ f j)
    (j : J) (hj : j ∈ l) : f j ≤ total l f := by
  unfold total
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    rw [weigh, mul_one]
    rcases List.mem_cons.mp hj with rfl | hx
    · have u := weigh_mono (fun _ => (1:K)) l (fun _ => zero_lt_one)
        (f:=fun _ => 0) h
      rw [(weigh_lin _ l).zero] at u
      exact le_add_of_nonneg_right u
    · exact le_trans (ih hx) (le_add_of_nonneg_left (h i))

/-- Positive intersection rank must give one of the listed common images.
In the application each index encodes a pair of full-rank projection maps. -/
structure Matches (l : List J) (r : T → T → Nat) (dim : J → Nat)
    (left right : J → T → Y) : Prop where
  witness : ∀ t u, r t u ≠ 0 → ∃ j ∈ l, dim j = r t u ∧ left j t = right j u

theorem rank_cover (l : List J) (r : T → T → Nat) (dim : J → Nat)
    (left right : J → T → Y) (hr : Matches l r dim left right)
    (b : K) (hb : 0 ≤ b) (t u : T) :
    b ^ r t u ≤ 1 + total l (fun j => ind (left j t = right j u) * b ^ dim j) := by
  have nn : ∀ j, (0:K) ≤ ind (left j t = right j u) * b ^ dim j :=
    fun _ => mul_nonneg (indnonneg _) (pow_nonneg hb _)
  by_cases z : r t u = 0
  · rw [z,pow_zero]
    apply le_add_of_nonneg_right
    have hh := totalmono l (f:=fun _ => 0) nn
    simpa only [total,(weigh_lin _ l).zero] using hh
  · obtain ⟨j,hj,he,hm⟩ := hr.witness t u z
    have h := term_le l _ nn j hj
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    simpa only [ind, if_pos hm,one_mul,he] using h

/-- One-sided marginal estimates suffice even if projection laws differ. -/
theorem rank_average (q : Law T K) (l : List J) (r : T → T → Nat) (dim : J → Nat)
    (left right : J → T → Y) (hr : Matches l r dim left right)
    (b : K) (hb : 0 ≤ b) (w : J → K)
    (flat : ∀ j t, q.ev (fun u => ind (left j t = right j u)) ≤ w j) (t : T) :
    q.ev (fun u => b ^ r t u) ≤ 1 + total l (fun j => w j * b ^ dim j) := by
  have h := q.mono (rank_cover l r dim left right hr b hb t)
  apply le_trans h
  rw [q.lin.plus,q.one,q.swap (total l) (weigh_lin _ l) (fun u j => ind (left j t = right j u) * b ^ dim j)]
  apply add_le_add (le_refl _)
  apply totalmono
  intro j
  rw [q.lin.times]
  exact mul_le_mul_of_nonneg_right (flat j t) (pow_nonneg hb _)

def rate (q : Law T K) (F : T → M → Prop) (m : M) : K :=
  q.ev (fun t => ind (F t m))

theorem mean_rate (q : Law T K) (u : Law M K) (F : T → M → Prop)
    (p : K) (single : ∀ t, u.ev (fun m => ind (F t m)) = p) :
    u.ev (rate q F) = p := by
  unfold rate
  rw [u.swap q.ev q.lin (fun m t => ind (F t m))]
  simp only [single, q.const]

theorem pair_rate (q : Law T K) (u : Law M K) (F : T → M → Prop) :
    u.ev (fun m => rate q F m * rate q F m) =
    q.ev (fun t => q.ev (fun v =>
      u.ev (fun m => ind (F t m) * ind (F v m)))) := by
  have h (m : M) : rate q F m * rate q F m =
      q.ev (fun t => q.ev (fun v => ind (F t m) * ind (F v m))) := by
    simp only [mulEv, q.lin.times, rate]
  simp only [h]
  rw [u.swap q.ev q.lin (fun m t => q.ev (fun v => ind (F t m) * ind (F v m)))]
  apply congrArg q.ev
  funext t
  exact u.swap q.ev q.lin _

/-- Work with the complement of the event that any candidate succeeds. -/
def missed (F : T → M → Prop) (m : M) : K := ind (¬∃ t, F t m)

theorem variance_miss (q : Law T K) (u : Law M K) (F : T → M → Prop)
    (p δ : K) (hp : 0 < p) (h1 : u.ev (rate q F) = p)
    (h2 : u.ev (fun m => rate q F m * rate q F m) ≤ (1 + δ) * (p*p)) :
    u.ev (missed F) ≤ δ := by
  have h (m : M) :
      missed F m * (p*p) ≤ (rate q F m - p) * (rate q F m - p) := by
    by_cases he : ∃ t, F t m
    · rw [missed,ind,if_neg (not_not.mpr he),zero_mul]
      exact mul_self_nonneg _
    · have hf (t : T) : ¬F t m := fun h => he ⟨t,h⟩
      have hz : rate q F m = 0 := by simp only [rate,ind,if_neg (hf _),q.lin.zero]
      rw [missed,ind,if_pos he,one_mul,hz,zero_sub,neg_mul_neg]
  have hh := u.mono h
  simp only [sub_mul,mul_sub,u.diff,u.lin.times,mulEv,u.const,h1,sub_self,sub_zero] at hh
  rw [add_mul,one_mul,add_comm] at h2
  apply le_of_mul_le_mul_right _ (mul_pos hp hp)
  exact le_trans hh (sub_le_iff_le_add.mpr h2)

theorem hash_miss (q : Law T K) (u : Law M K) (F : T → M → Prop)
    (l : List J) (r : T → T → Nat) (dim : J → Nat)
    (left right : J → T → Y) (hr : Matches l r dim left right)
    (b : K) (hb : 0 ≤ b) (w : J → K)
    (flat : ∀ j t, q.ev (fun v => ind (left j t = right j v)) ≤ w j)
    (p : K) (hp : 0 < p) (single : ∀ t, u.ev (fun m => ind (F t m)) = p)
    (pair : ∀ t v, u.ev (fun m => ind (F t m) * ind (F v m)) ≤ b ^ r t v * (p*p)) :
    u.ev (missed F) ≤ total l (fun j => w j * b ^ dim j) := by
  apply variance_miss q u F p _ hp (mean_rate q u F p single)
  rw [pair_rate]
  have h (t : T) := q.mono (pair t)
  simp only [q.lin.times] at h
  have k (t : T) := le_trans (h t)
    (mul_le_mul_of_nonneg_right (rank_average q l r dim left right hr b hb w flat t)
      (mul_nonneg hp.le hp.le))
  simpa only [q.const] using q.mono k


/-- An equiprobable partition by a transitive action. The finite name list
must label every outcome exactly once. All cells must be translates of the
specified event E by maps preserving the base law. -/
def Orbit (q : Law T K) (E : T → Prop) (n : K) : Prop :=
  ∃ (I : Type) (l : List I) (e : I → T → Prop),
   total l (fun _ => (1:K)) = n ∧
   (∀ t, total l (fun i => ind (e i t)) = (1:K)) ∧
   ∀ i ∈ l, ∃ g : T → T, (∀ f, q.ev (fun t => f (g t)) = q.ev f) ∧
                              ∀ t, e i t ↔ E (g t)

theorem orbit_mass (q : Law T K) (E : T → Prop) {n : K} (o : Orbit q E n) :
    q.ev (fun t => ind (E t)) * n = 1 := by
  obtain ⟨I,l,e,card,partition,acts⟩ := o
  have same (i : I) (hi : i ∈ l) :
      q.ev (fun t => ind (e i t)) = q.ev (fun t => ind (E t)) := by
    obtain ⟨g,ginv,gpair⟩ := acts i hi
    simp only [gpair]
    exact ginv (fun t => ind (E t))
  have eqSum (k : List I) (inside : ∀ i ∈ k, i ∈ l) :
      total k (fun i => q.ev (fun t => ind (e i t))) =
      total k (fun _ => q.ev (fun t => ind (E t))) := by
    unfold total
    induction k with
    | nil => rfl
    | cons i k ih =>
      rw [weigh,weigh,same i (inside i (List.mem_cons_self ..))]
      exact congrArg (_ + ·) (ih (fun j hj => inside j (List.mem_cons_of_mem _ hj)))
  calc
    _ = total l (fun _ => q.ev (fun t => ind (E t))) := by
      rw [← card, mul_comm]
      have h := (weigh_lin (fun _ : I => (1:K)) l).times (fun _ => 1)
        (q.ev (fun t => ind (E t)))
      simpa only [one_mul,total] using h.symm
    _ = total l (fun i => q.ev (fun t => ind (e i t))) := (eqSum l (fun _ z => z)).symm
    _ = q.ev (fun t => total l (fun i => ind (e i t))) :=
          (q.swap (total l) (weigh_lin _ l) (fun t i => ind (e i t))).symm
    _ = 1 := by simp only [partition,q.one]

theorem orbit_rate (q : Law T K) (E : T → Prop) {n : K}
    (hn : 0 < n) (o : Orbit q E n) : q.ev (fun v => ind (E v)) = 1/n :=
  (eq_div_iff hn.ne').mpr (orbit_mass q E o)

/-- A left projection value need not belong to the right image. -/
theorem projection (q : Law T K) (E : T → Prop) {n : K}
    (hn : 0 < n) (o : (∃ t, E t) → Orbit q E n) :
    q.ev (fun v => ind (E v)) ≤ 1/n := by
  by_cases hs : ∃ t, E t
  · exact (orbit_rate q E hn (o hs)).le
  · have h (v : T) : ¬ E v := fun hv => hs ⟨v,hv⟩
    simp only [ind, if_neg (h _),q.lin.zero]
    exact (div_pos zero_lt_one hn).le

/-- If single and joint hash outputs range over transitive orbits and
joint alphabet size times the overlap multiplier equals n², this gives
the covariance formula including the diagonal. -/
theorem joint_rate (u : Law M K) (E E' : M → Prop) (n c d : K)
    (hn : 0 < n) (hc : 0 < c) (hd : d*c=n*n)
    (o : Orbit u (fun m => E m ∧ E' m) c) :
    u.ev (fun m => ind (E m) * ind (E' m)) = d * ((1/n)*(1/n)) := by
  have h (m : M) : ind (E m) * ind (E' m) = (ind (E m ∧ E' m) : K) := by
    by_cases h : E m <;> simp [h,ind]
  simp only [h]
  rw [orbit_rate u _ hc o]
  apply (div_eq_iff hc.ne').mpr
  calc
    1 = (1/n * n) * (1/n * n) := by
      rw [div_mul_cancel₀ _ hn.ne',one_mul]
    _ = (1/n * (1/n)) * (n*n) := by ac_rfl
    _ = d * ((1/n)*(1/n)) * c := by rw [← hd]; ac_rfl

theorem overlap_miss (q : Law T K) (u : Law M K) (F : T → M → Prop)
    (l : List J) (r : T → T → Nat) (dim : J → Nat)
    (left right : J → T → Y) (hr : Matches l r dim left right)
    (b : K) (hb : 0 ≤ b) (N : J → K) (hN : ∀ j, 0 < N j)
    (flat : ∀ j t, (∃ v, left j t = right j v) →
       Orbit q (fun v => left j t = right j v) (N j))
    (n : K) (hn : 0 < n) (single : ∀ t, Orbit u (F t) n)
    (pair : ∀ t v, ∃ c : K, 0 < c ∧ b ^ r t v * c = n*n ∧
               Orbit u (fun m => F t m ∧ F v m) c) :
    u.ev (missed F) ≤ total l (fun j => (1/N j) * b ^ dim j) := by
  apply hash_miss q u F l r dim left right hr b hb (fun j => 1/N j) _
          (1/n) (div_pos zero_lt_one hn) (fun t => orbit_rate _ _ hn (single t))
  · intro t v
    obtain ⟨c,hc,hrank,ho⟩ := pair t v
    exact (joint_rate _ _ _ n c _ hn hc hrank ho).le
  · intro j t
    exact projection _ _ (hN j) (flat j t)


theorem total_nn (l : List J) (f : J → K) (nn : ∀ j, 0 ≤ f j) :
    0 ≤ total l f := by
  have h := totalmono l (f:=fun _ => 0) nn
  simpa only [total, (weigh_lin _ l).zero] using h

/-- Count retained words in one projected dictionary. A word's syndrome
has n equiprobable values by the orbit hypothesis. -/
theorem expected_size (u : Law M K) (words : List Y) (keep : Y → M → Prop)
    (n : K) (hn : 0 < n) (flat : ∀ y, Orbit u (keep y) n) :
    u.ev (fun m => total words (fun y => ind (keep y m))) =
    total words (fun _ => (1:K)) * (1/n) := by
  rw [u.swap (total words) (weigh_lin _ words) (fun m y => ind (keep y m))]
  have a (y : Y) := orbit_rate u _ hn (flat y)
  simp only [a]
  have h := (weigh_lin (fun _ : Y => (1:K)) words).times (fun _ => 1) (1/n)
  simpa only [one_mul,total] using h

/-- Select ONE hash across all anchors and dictionaries, without any
independence between anchors, or between dictionary sizes. For the paper
choose τ=1/2 and h j = 1/(4 b E_j) on b charged indices. -/
theorem simultaneous (anchors : Law A K) (u : Law M K)
    (loss : A → M → K) (loss_nn : ∀ x m, 0 ≤ loss x m)
    (δ : K) (bad : ∀ x, u.ev (loss x) ≤ δ)
    (charged : List J) (size : J → M → K) (size_nn : ∀ j m, 0 ≤ size j m)
    (h bound : J → K) (hpos : ∀ j, 0 ≤ h j)
    (avg : ∀ j, u.ev (size j) ≤ bound j)
    (τ : K) (margin : δ + total charged (fun j => bound j * h j) < τ) :
    ∃ m, anchors.ev (fun x => loss x m) < τ ∧
         ∀ j ∈ charged, size j m * h j < τ := by
  let f (m : M) := anchors.ev (fun x => loss x m)
  let g (m : M) (j : J) := size j m * h j
  have hf : u.ev f ≤ δ := by
    unfold f
    rw [u.swap anchors.ev anchors.lin (fun m x => loss x m)]
    simpa only [anchors.const] using anchors.mono bad
  have hg : u.ev (fun m => total charged (g m)) ≤
      total charged (fun j => bound j * h j) := by
    rw [u.swap (total charged) (weigh_lin _ charged) g]
    apply totalmono
    intro j
    unfold g
    rw [u.lin.times]
    exact mul_le_mul_of_nonneg_right (avg j) (hpos j)
  have witness : ∃ m, f m + total charged (g m) < τ := by
    apply Classical.byContradiction
    intro hn
    have n (m : M) : τ ≤ f m + total charged (g m) :=
      le_of_not_gt (fun hp => hn ⟨m,hp⟩)
    have lo := u.mono n
    rw [u.const, u.lin.plus] at lo
    exact not_lt_of_ge (le_trans lo (add_le_add hf hg)) margin
  obtain ⟨m,hm⟩ := witness
  have nn (j : J) : 0 ≤ g m j := mul_nonneg (size_nn j m) (hpos j)
  refine ⟨m,lt_of_le_of_lt (le_add_of_nonneg_right (total_nn _ _ nn)) hm,?_⟩
  intro j hj
  exact lt_of_le_of_lt (le_trans (term_le _ _ nn j hj)
    (le_add_of_nonneg_left (anchors.nonneg (fun x => loss_nn x m)))) hm

/-- Combining the probability argument and selection lemma.
The candidate alphabet T may differ from anchor to anchor. -/
theorem covered (anchors : Law A K) (u : Law M K)
    (T : A → Type) (F : ∀ x, T x → M → Prop)
    (δ : K) (bad : ∀ x, u.ev (missed (F x)) ≤ δ)
    (charged : List J) (words : J → List Y) (keep : J → Y → M → Prop)
    (b : K) (hb : 0 < b) (flat : ∀ j y, Orbit u (keep j y) b)
    (h : J → K) (hpos : ∀ j, 0 ≤ h j)
    (τ : K) (margin : δ + total charged
       (fun j => total (words j) (fun _ => (1:K)) * (1/b) * h j) < τ) :
    ∃ m, anchors.ev (fun x => missed (F x) m) < τ ∧
         ∀ j ∈ charged, total (words j) (fun y => ind (keep j y m)) * h j < τ := by
  apply simultaneous anchors u (fun x => missed (F x)) (fun x m => indnonneg _)
    δ bad charged (fun j m => total (words j) (fun y => ind (keep j y m)))
    (fun j m => total_nn _ _ (fun y => indnonneg _))
    h _ hpos _ τ margin
  exact fun j => (expected_size u (words j) (keep j) b hb (flat j)).le


/-- Finite rank facts required for one anchor. In the application n is the
cardinality of the single hash-output image, b = 2^r for r check rows.
J lists projection pairs, and N j is the right projected type size. -/
structure RankData (q : Law T K) (u : Law M K) (F : T → M → Prop)
    (b δ : K) (J Y : Type) where
  l : List J
  rank : T → T → Nat
  dim : J → Nat
  left : J → T → Y
  right : J → T → Y
  overlap : Matches l rank dim left right
  N : J → K
  pos : ∀ j, 0 < N j
  flat : ∀ j t, (∃ v, left j t = right j v) →
            Orbit q (fun v => left j t = right j v) (N j)
  n : K
  hn : 0 < n
  single : ∀ t, Orbit u (F t) n
  pair : ∀ t v, ∃ c : K, 0 < c ∧ b ^ rank t v * c = n*n ∧
               Orbit u (fun m => F t m ∧ F v m) c
  budget : total l (fun j => 1/N j * b ^ dim j) ≤ δ

variable {I Z : Type}

/-- Given the transitivity, cardinalities and overlap witnesses, a common
hash achieves the prescribed missed-anchor and size thresholds. -/
theorem shared (anchors : Law A K) (u : Law M K) (T : A → Type)
    (q : ∀ x, Law (T x) K) (F : ∀ x, T x → M → Prop)
    (b δ : K) (hb : 0 < b)
    (facts : ∀ x, RankData (q x) u (F x) b δ J Y)
    (charged : List I) (words : I → List Z) (keep : I → Z → M → Prop)
    (flat : ∀ i y, Orbit u (keep i y) b)
    (h : I → K) (hpos : ∀ i, 0 ≤ h i)
    (τ : K) (margin : δ + total charged
       (fun i => total (words i) (fun _ => (1:K)) * (1/b) * h i) < τ) :
    ∃ m, anchors.ev (fun x => missed (F x) m) < τ ∧
         ∀ i ∈ charged, total (words i) (fun y => ind (keep i y m)) * h i < τ := by
  apply covered anchors u T F δ _ charged words keep b hb flat h hpos τ margin
  intro x
  let a := facts x
  exact le_trans (overlap_miss (q x) u (F x) a.l a.rank a.dim a.left a.right
    a.overlap b hb.le a.N a.pos a.flat a.n a.hn a.single a.pair) a.budget

#print axioms H05.orbit_mass
#print axioms H05.rank_cover
#print axioms H05.variance_miss
#print axioms H05.overlap_miss
#print axioms H05.shared
end
end H05

