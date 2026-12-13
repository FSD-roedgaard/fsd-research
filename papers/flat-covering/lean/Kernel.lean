import Cover
/-! One common kernel for the anchor and the dictionary.
Weight each dictionary penalty by the mass of anchors in the kernel.
This avoids requiring concentration of the number of retained anchors.
-/
namespace H05
open H03
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A M I J Y Z : Type}

/-- Select one draw when the expected costs are bounded under the
retained-anchor law. R is the retained mass and L the missed retained mass. -/
theorem weighted_choice (u : Law M K)
    (R L : M → K) (rn : ∀ m, 0 ≤ R m) (ln : ∀ m, 0 ≤ L m)
    (p δ a : K) (hp : 0 < p) (ha : 0 ≤ a)
    (retain : u.ev R = p) (bad : u.ev L ≤ δ * p)
    (charged : List I) (D : I → M → K) (dn : ∀ i m, 0 ≤ D i m)
    (h bound : I → K) (hn : ∀ i, 0 ≤ h i)
    (cost : ∀ i, u.ev (fun m => D i m * R m) ≤ bound i * p)
    (margin : δ + a + total charged (fun i => bound i * h i) < 1) :
    ∃ m, L m + a * p < R m ∧ ∀ i ∈ charged, D i m * h i < 1 := by
  let g (m : M) (i : I) := D i m * R m * h i
  have hg : u.ev (fun m => total charged (g m)) ≤
      total charged (fun i => bound i * h i) * p := by
    rw [u.swap (total charged) (weigh_lin _ charged) g]
    unfold total
    rw [← (weigh_lin _ charged).times]
    apply totalmono
    intro i
    unfold g
    rw [u.lin.times,mul_right_comm (bound i)]
    exact mul_le_mul_of_nonneg_right (cost i) (hn i)
  have witness : ∃ m, L m + a * p + total charged (g m) < R m := by
    apply Classical.byContradiction
    intro ht
    have lo (m : M) : R m ≤ L m + a * p + total charged (g m) :=
      le_of_not_gt (fun h => ht ⟨m,h⟩)
    have lm := u.mono lo
    rw [retain,u.lin.plus,u.lin.plus,u.const] at lm
    have hm := mul_lt_mul_of_pos_right margin hp
    rw [one_mul,add_mul,add_mul] at hm
    exact not_lt_of_ge (le_trans lm (add_le_add (add_le_add bad (le_refl _)) hg)) hm
  obtain ⟨m, hm⟩ := witness
  have nn (i : I) : 0 ≤ g m i :=
    mul_nonneg (mul_nonneg (dn i m) (rn m)) (hn i)
  refine ⟨m,lt_of_le_of_lt (le_add_of_nonneg_right (total_nn _ _ nn)) hm,?_⟩
  intro i hi
  have ti := lt_of_le_of_lt (le_trans (term_le _ _ nn i hi)
    (le_add_of_nonneg_left (add_nonneg (ln m) (mul_nonneg ha hp.le)))) hm
  unfold g at ti
  rw [mul_right_comm] at ti
  apply lt_of_not_ge
  intro he
  have hh := mul_le_mul_of_nonneg_right he (rn m)
  rw [one_mul] at hh
  exact not_lt_of_ge hh ti

/-- A conditional law on the actual subset of retained hashes.
The identity is required for every test function, without postulating any
independence of the candidate events and the dictionary. -/
def Restriction (u : Law M K) (P : M → Prop)
    (v : Law {m : M // P m} K) (p : K) : Prop :=
  ∀ f : M → K, u.ev (fun m => f m * ind (P m)) = v.ev (fun z => f z.val) * p

theorem restricted_choice (anchors : Law A K) (u : Law M K)
    (P : A → M → Prop) (v : ∀ x, Law {m : M // P x m} K)
    (p δ a : K) (hp : 0 < p) (ha : 0 ≤ a)
    (cond : ∀ x, Restriction u (P x) (v x) p)
    (loss : A → M → K) (ln : ∀ x m, 0 ≤ loss x m)
    (bad : ∀ x, (v x).ev (fun z => loss x z.val) ≤ δ)
    (charged : List I) (D : I → M → K) (dn : ∀ i m, 0 ≤ D i m)
    (h bound : I → K) (hn : ∀ i, 0 ≤ h i)
    (cost : ∀ i x, (v x).ev (fun z => D i z.val) ≤ bound i)
    (margin : δ + a + total charged (fun i => bound i * h i) < 1) :
    ∃ m, anchors.ev (fun x => loss x m * ind (P x m)) + a * p <
         anchors.ev (fun x => ind (P x m)) ∧ ∀ i ∈ charged, D i m * h i < 1 := by
  apply weighted_choice u (fun m => anchors.ev (fun x => ind (P x m)))
    (fun m => anchors.ev (fun x => loss x m * ind (P x m)))
    (fun m => anchors.nonneg (fun x => indnonneg _))
    (fun m => anchors.nonneg (fun x => mul_nonneg (ln x m) (indnonneg _)))
    p δ a hp ha _ _ charged D dn h bound hn _ margin
  · have hs (x : A) : u.ev (fun m => ind (P x m)) = p := by
      simpa only [one_mul,(v x).one] using cond x (fun _ => 1)
    rw [u.swap anchors.ev anchors.lin (fun m x => ind (P x m))]
    simp only [hs,anchors.const]
  · rw [u.swap anchors.ev anchors.lin (fun m x => loss x m * ind (P x m))]
    have hx (x : A) := le_trans (cond x (loss x)).le
      (mul_le_mul_of_nonneg_right (bad x) hp.le)
    simpa only [anchors.const] using anchors.mono hx
  · intro i
    simp only [← mulEv]
    rw [u.swap anchors.ev anchors.lin (fun m x => D i m * ind (P x m))]
    have hx (x : A) := le_trans (cond x (D i)).le
      (mul_le_mul_of_nonneg_right (cost i x) hp.le)
    simpa only [anchors.const] using anchors.mono hx


/-- Common-kernel selection from per-anchor rank data and conditional
dictionary orbits. F is defined on all hashes, but its rank data are only
required on the hashes retaining x. -/
theorem kernel_choice (anchors : Law A K) (u : Law M K)
    (P : A → M → Prop) (v : ∀ x, Law {m : M // P x m} K)
    (p δ a : K) (hp : 0 < p) (ha : 0 ≤ a)
    (cond : ∀ x, Restriction u (P x) (v x) p)
    (T : A → Type) (q : ∀ x, Law (T x) K) (F : ∀ x, T x → M → Prop)
    (b : K) (hb : 0 < b)
    (facts : ∀ x, RankData (q x) (v x) (fun t z => F x t z.val) b δ J Y)
    (charged : List I) (words : I → List Z) (keep : I → Z → M → Prop)
    (flat : ∀ i x y, Orbit (v x) (fun z => keep i y z.val) b)
    (h : I → K) (hn : ∀ i, 0 ≤ h i)
    (margin : δ + a + total charged
       (fun i => total (words i) (fun _ => (1:K)) * (1/b) * h i) < 1) :
    ∃ m, anchors.ev (fun x => missed (F x) m * ind (P x m)) + a * p <
         anchors.ev (fun x => ind (P x m)) ∧
         ∀ i ∈ charged, total (words i) (fun y => ind (keep i y m)) * h i < 1 := by
  apply restricted_choice anchors u P v p δ a hp ha cond
    (fun x => missed (F x)) (fun x m => indnonneg _) _ charged
    (fun i m => total (words i) (fun y => ind (keep i y m)))
    (fun i m => total_nn _ _ (fun y => indnonneg _)) h _ hn _ margin
  · intro x
    let d := facts x
    exact le_trans (overlap_miss (q x) (v x) (fun t z => F x t z.val)
      d.l d.rank d.dim d.left d.right d.overlap b hb.le d.N d.pos d.flat d.n d.hn
      d.single d.pair) d.budget
  · intro i x
    exact (expected_size (v x) (words i) (fun y z => keep i y z.val)
      b hb (flat i x)).le

#print axioms H05.weighted_choice
#print axioms H05.restricted_choice
#print axioms H05.kernel_choice
end
end H05
