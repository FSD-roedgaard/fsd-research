import Bent
import Filtered
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-! Integer Walsh obstruction for a first gate in a free-affine AND circuit.
    Uses the shared circuit definition from C07. No assumption on depth. -/
namespace C07Quartic
open C07Elim C07Poly Finset
open scoped Classical
noncomputable section
variable {ι X : Type} [Fintype X]

def sg (b : Bool) : ℤ := if b then -1 else 1

def score (w : X → ℤ) (f : Wire X) : ℤ := ∑ x, w x * sg (f x)

theorem identity (w : X → ℤ) (f a b : Wire X) :
    2 * score w (bx f (ba a b)) =
      score w f + score w (bx f a) + score w (bx f b) - score w (bx (bx f a) b) := by
  unfold score
  rw [mul_sum, ←sum_add_distrib, ←sum_add_distrib, ←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  simp only [bx,ba]
  cases f x <;> cases a x <;> cases b x <;> simp [sg] <;> ring

/-- Any common divisor of signed weighted sums of the initial wires persists,
    up to one power of two per charged AND, for every wire of the circuit. -/
theorem propagate {V W : Wire X → Prop} {k : ℕ} {M : ℤ} (w : X → ℤ)
    (r : Run V k W) (cl : Closed V)
    (init : ∀ g, V g → M ∣ score w g) (f) (out : W f) :
    M ∣ 2^k * score w f := by
  induction r generalizing w with
  | nil => simpa using init f out
  | @next V W k a b ha hb tail ih =>
    let v := fun x => 2*w x
    have dbl (g) : score v g = 2 * score w g := by
      simp [score,v,mul_assoc,mul_sum]
    have step : ∀ g, adjoin V (ba a b) g → M ∣ score v g := by
      rintro g (hg | ⟨h,hh,rfl⟩)
      · rw [dbl]; exact dvd_mul_of_dvd_right (init g hg) _
      · rw [dbl,identity]
        exact dvd_sub (dvd_add (dvd_add (init h hh) (init _ (cl.xor hh ha)))
          (init _ (cl.xor hh hb))) (init _ (cl.xor (cl.xor hh ha) hb))
    have use := ih v (adjoinClosed cl _) step out
    rwa [dbl, ←mul_assoc, ←pow_succ] at use

def plain (f : Wire X) : ℤ := score (fun _ => 1) f
def diff (a : Wire X) : X → ℤ := fun x => 1 - sg (a x)

theorem difference (a f : Wire X) :
    score (diff a) f = plain f - plain (bx f a) := by
  unfold plain score
  rw [←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  simp only [diff,bx]
  cases a x <;> cases f x <;> decide

def Moving (a : Wire X) := ¬∃ c, ∀ x, a x = c

/-- For a first gate, the difference functional in its operand direction
    has the initial divisor for free. A constant operand is redundant. -/
theorem first {V W : Wire X → Prop} {k : ℕ} {M : ℤ}
    (r : Run V (k+1) W) (cl : Closed V)
    (has : ∃ a, V a ∧ Moving a)
    (init : ∀ g, V g → M ∣ plain g) :
    ∃ a, V a ∧ Moving a ∧ ∀ f, W f → M ∣ 2^k * (plain f - plain (bx f a)) := by
  have base (a) (ha : V a) (g) (hg : V g) : M ∣ score (diff a) g := by
    rw [difference]
    exact dvd_sub (init _ hg) (init _ (cl.xor hg ha))
  cases r with
  | @next _ _ _ a b ha hb tail =>
    by_cases hm : Moving a
    · refine ⟨a,ha,hm,?_⟩
      have next : ∀ g, adjoin V (ba a b) g → M ∣ score (diff a) g := by
        rintro g (hg | ⟨h,hh,rfl⟩)
        · exact base a ha g hg
        · have eqn : score (diff a) (bx h (ba a b)) = score (diff a) (bx h b) := by
            refine sum_congr rfl ?_
            intro x _
            cases e : a x <;> simp [bx,ba,diff,e,sg]
          rw [eqn]
          exact base a ha _ (cl.xor hh hb)
      intro f out
      rw [←difference]
      exact propagate _ tail (adjoinClosed cl _) next f out
    · obtain ⟨c,e⟩ := not_not.mp hm
      have ab : V (ba a b) := by
        cases c
        · rw [show ba a b = zero from by funext x; simp [ba,e,zero]]
          exact cl.nil
        · rw [show ba a b = b from by funext x; simp [ba,e]]
          exact hb
      obtain ⟨z,hz,mz⟩ := has
      refine ⟨z,hz,mz,?_⟩
      intro f out
      rw [←difference]
      refine propagate _ tail (adjoinClosed cl _) ?_ f out
      rintro g (hg | ⟨h,hh,rfl⟩)
      · exact base z hz _ hg
      · exact base z hz _ (cl.xor hh ab)

variable [Fintype ι]
omit [Fintype ι] in
theorem affine_flip (f : Wire (Wire ι)) (h : Aff ι f) (x y) :
    f (bx x y) = (f x ^^ (f y ^^ f zero)) := by
  induction h with
  | const b => simp
  | var i => simp [bx,zero]
  | @add a b _ _ i j =>
    simp only [bx] at i j ⊢
    rw [i,j,exchange (a x) _ (b x), exchange (a y)]

theorem affine_div (f : Wire (Wire ι)) (h : Aff ι f) :
    (2:ℤ)^Fintype.card ι ∣ plain f := by
  by_cases hc : ∀ y, f y = f zero
  · simp only [plain,score,hc,one_mul,sum_const,card_univ,nsmul_eq_mul]
    simp [Wire, Fintype.card_fun]
  · obtain ⟨y,hy⟩ := not_forall.mp hc
    have invol (z : Wire ι) : bx (bx z y) y = z := by
      funext i; simp [bx,Bool.xor_assoc]
    let e : Wire ι ≃ Wire ι := ⟨fun z => bx z y,fun z => bx z y,invol,invol⟩
    have eqn := e.sum_comp (fun z => sg (f z))
    have opp (z) : sg (f (e z)) = -sg (f z) := by
      change sg (f (bx z y)) = _
      rw [affine_flip f h]
      cases a : f y <;> cases b : f zero <;> cases f z <;> simp_all [sg]
    simp only [opp,sum_neg_distrib] at eqn
    have zeroSum : (∑ z, sg (f z)) = 0 := by omega
    simp [plain,score,zeroSum]


def lin (t : Wire ι) (c : Bool) : Wire (Wire ι) := fun x => dot t x ^^ c

theorem lin_add (t v : Wire ι) (c d : Bool) :
    bx (lin t c) (lin v d) = lin (bx t v) (c ^^ d) := by
  funext x
  simp only [bx,lin]
  rw [dot_comm t x,dot_comm v x, dot_comm _ x]
  rw [(dot_linear x).xor,exchange]

theorem all_affine (a : Wire (Wire ι)) (ha : Aff ι a) :
    ∃ t c, a = lin t c := by
  induction ha with
  | const b => exact ⟨zero,b,by funext x; simp [lin,dot_zero]⟩
  | var i => exact ⟨unitAt i,false,by funext x; simp [lin,dot_unit]⟩
  | add _ _ i j =>
    obtain ⟨t,c,rfl⟩ := i
    obtain ⟨v,d,rfl⟩ := j
    exact ⟨_,_,lin_add t v c d⟩

theorem is_affine (t : Wire ι) (c : Bool) : Aff ι (lin t c) := by
  refine Aff.add (f := dot t) ?_ (.const c)
  unfold dot
  induction (univ : Finset ι).toList with
  | nil => exact .const false
  | cons i l ih =>
    refine Aff.add (f := fun x : Wire ι => t i && x i) ?_ ih
    cases e : t i
    · exact .const false
    · simpa using (Aff.var i : Aff ι _)

omit [Fintype ι] in
theorem hasMoving [Nonempty ι] : ∃ a, Aff ι a ∧ Moving a := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨_,.var i,?_⟩
  rintro ⟨c,hc⟩
  have h := (hc (fun _ => false)).trans (hc (fun _ => true)).symm
  contradiction

/-- The scale k+1 here denotes the allowed number of AND gates.
    The inequality permits a circuit using fewer gates as well. -/
theorem leading [Nonempty ι] {m k : ℕ} {W} {f}
    (r : Run (Aff ι) m W) (h : m ≤ k+1) (out : W f) :
    ∃ v : Wire ι, v ≠ zero ∧ ∃ c, ∀ t,
      (2:ℤ)^Fintype.card ι ∣ 2^k *
      (plain (bx f (lin t false)) - plain (bx f (lin (bx t v) c))) := by
  have tt : ∃ a, Aff ι a ∧ Moving a ∧ ∀ t,
      (2:ℤ)^Fintype.card ι ∣ 2^k *
      (plain (bx f (lin t false)) - plain (bx (bx f (lin t false)) a)) := by
    cases m with
    | zero =>
      cases r
      obtain ⟨a,ha,ma⟩ := hasMoving (ι:=ι)
      refine ⟨a,ha,ma,fun t => dvd_mul_of_dvd_right ?_ _⟩
      have u := Aff.add out (is_affine t false)
      exact dvd_sub (affine_div _ u) (affine_div _ (.add u ha))
    | succ j =>
      obtain ⟨a,ha,ma,p⟩ := first r base_closed hasMoving affine_div
      refine ⟨a,ha,ma,?_⟩
      intro t
      have u := p _ ((runClosed r base_closed).xor out (preserve r (is_affine t false)))
      have hk : j ≤ k := by omega
      exact dvd_trans u (mul_dvd_mul_right (pow_dvd_pow _ hk) _)
  obtain ⟨a,ha,ma,p⟩ := tt
  obtain ⟨v,c,rfl⟩ := all_affine _ ha
  refine ⟨v,?_,c,?_⟩
  · rintro rfl
    exact ma ⟨c,fun x => by simp [lin,dot_zero]⟩
  · intro t
    have ea : bx (bx f (lin t false)) (lin v c) = bx f (lin (bx t v) c) := by
      have h1 := lin_add t v false c
      simp only [Bool.false_xor] at h1
      rw [← h1]
      funext x
      exact Bool.xor_assoc .. 
    exact ea ▸ p t

abbrev F := ZMod 2
def val (x : Bool) : F := if x then 1 else 0

/-- Normalized integer Walsh data, including either constant shift. -/
def Layer (f : Wire (Wire ι)) (p : ℕ) (P : Wire ι → F) :=
  ∀ t c, ∃ z : ℤ, plain (bx f (lin t c)) = 2^p * z ∧ (z : F) = P t

theorem hasPeriod [Nonempty ι] {m k p : ℕ} {W} {f P}
    (r : Run (Aff ι) m W) (h : m ≤ k+1) (out : W f)
    (n : Fintype.card ι = k+p+1) (layer : Layer f p P) :
    ∃ v : Wire ι, v ≠ zero ∧ ∀ t, P t = P (bx t v) := by
  obtain ⟨v,mv,c,d⟩ := leading r h out
  refine ⟨v,mv,?_⟩
  intro t
  obtain ⟨a,x,hx⟩ := layer t false
  obtain ⟨b,y,hy⟩ := layer (bx t v) c
  have u := d t
  rw [n,x,y,←mul_sub,←mul_assoc,←pow_add,pow_succ] at u
  have nz : (2:ℤ)^(k+p) ≠ 0 := pow_ne_zero _ (by decide)
  have dv : (2:ℤ) ∣ a-b := (mul_dvd_mul_iff_left nz).mp u
  rw [←hx,←hy,←sub_eq_zero,←Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) 2).mpr dv

/-- Polar of the all-pair quadratic, tested only against unit vectors. -/
def AllPairs (P : Wire ι → F) :=
  ∀ (v : Wire ι) (i : ι),
    (P (bx (unitAt i) v) - P (unitAt i)) - (P (bx zero v) - P zero) =
      (∑ j, val (v j)) - val (v i)

theorem noPeriod {P : Wire ι → F} (he : Even (Fintype.card ι))
    (pairs : AllPairs P) (v : Wire ι) (period : ∀ t, P t = P (bx t v)) :
    v = zero := by
  let a := ∑ j, val (v j)
  have ha (i) : a = val (v i) := by
    have z := pairs v i
    rw [←period,←period,sub_self,sub_self,sub_self] at z
    exact sub_eq_zero.mp z.symm
  have hz : a = 0 := by
    have hn : (Fintype.card ι : F) = 0 := by
      obtain ⟨k,h⟩ := even_iff_two_dvd.mp he
      rw [h,Nat.cast_mul,Nat.cast_ofNat,show (2:F)=0 from by decide,zero_mul]
    calc
      a = ∑ _ : ι, a := sum_congr rfl fun j _ => (ha j).symm
      _ = 0 := by simp [nsmul_eq_mul,hn]
  funext i
  have z := (ha i).symm.trans hz
  cases e : v i
  · rfl
  · rw [e] at z
    exact False.elim ((by decide : val true ≠ 0) z)

/-- Circuit lower bound, conditional only on the normalized spectral layer
    and its specified polar. The signed monomial expansion supplying those
    inputs in the manuscript has not been formalized here. -/
theorem obstruction [Nonempty ι] {m k p : ℕ} {W} {f P}
    (r : Run (Aff ι) m W) (out : W f)
    (n : Fintype.card ι = k+p+1) (he : Even (Fintype.card ι))
    (layer : Layer f p P) (pairs : AllPairs P) : k+2 ≤ m := by
  by_contra h
  obtain ⟨v,mv,hv⟩ := hasPeriod r (by omega : m ≤ k+1) out n layer
  exact mv (noPeriod he pairs v hv)


theorem automaticLayer {m k p : ℕ} {W} {f}
    (r : Run (Aff ι) m W) (h : m ≤ k+1) (out : W f)
    (n : Fintype.card ι = k+p+1) : ∃ P, Layer f p P := by
  have div (t) : (2:ℤ)^p ∣ plain (bx f (lin t false)) := by
    have u := propagate (fun _ => 1) r base_closed affine_div _
      ((runClosed r base_closed).xor out (preserve r (is_affine t false)))
    have v : (2:ℤ)^(m+p) ∣ (2:ℤ)^m * plain (bx f (lin t false)) :=
      dvd_trans (pow_dvd_pow _ (by omega)) u
    rw [pow_add] at v
    exact (mul_dvd_mul_iff_left (pow_ne_zero m (by decide : (2:ℤ) ≠ 0))).mp v
  choose z hz using div
  refine ⟨fun t => (z t : F),?_⟩
  intro t c
  cases c
  · exact ⟨z t,hz t,rfl⟩
  · have neg : plain (bx f (lin t true)) = -plain (bx f (lin t false)) := by
      unfold plain score
      rw [←sum_neg_distrib]
      refine sum_congr rfl ?_
      intro x _
      simp only [lin,bx]
      cases f x <;> cases dot t x <;> decide
    refine ⟨-z t,by rw [neg,hz,mul_neg],?_⟩
    rw [Int.cast_neg]
    exact (show ∀ u : F, -u = u from by decide) _

def Delta (P : Wire ι → F) (i : ι) (t : Wire ι) := P (bx (unitAt i) t) - P t

def Hessian (P : Wire ι → F) := ∀ (t : Wire ι) (i j : ι), i ≠ j →
    Delta P i (bx (unitAt j) t) - Delta P i t = 1

theorem integrate {P : Wire ι → F} (h : Hessian P) : AllPairs P := by
  intro v i
  let L (t : Wire ι) := (∑ j, val (t j)) - val (t i)
  have step (t : Wire ι) (j : ι) : Delta P i (bx (unitAt j) t) - Delta P i t =
      L (bx (unitAt j) t) - L t := by
    have add (k : ι) : val (bx (unitAt j) t k) =
        (if k=j then (1:F) else 0) + val (t k) := by
      by_cases eq : k=j
      · subst k
        cases e : t j <;> simp [bx,unitAt,val,e]
        decide
      · simp [bx,unitAt,eq]
    unfold L
    simp only [add,sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, if_true]
    by_cases eq : i=j
    · subst j
      have cancel : bx (unitAt i) (bx (unitAt i) t) = t := by
        funext z; simp [bx,←Bool.xor_assoc]
      simp only [Delta,cancel,if_true]
      generalize P t = a
      generalize P (bx (unitAt i) t) = b
      have e : a-b-(b-a) = 0 := (show ∀ x y : F, x-y-(y-x)=0 from by decide) _ _
      rw [e]
      ring
    · rw [h t i j eq,if_neg eq]
      ring
  let vec (s : Finset ι) : Wire ι := fun j => decide (j ∈ s)
  have intg (s : Finset ι) : Delta P i (vec s) - Delta P i zero = L (vec s) := by
    induction s using Finset.induction_on with
    | empty =>
      have ev : vec ∅ = zero := by funext j; simp [vec,zero]
      simp [ev,L,zero,val]
    | @insert j s hj ih =>
      have ev : vec (insert j s) = bx (unitAt j) (vec s) := by
        funext k
        by_cases e : k=j
        · subst k; simp [vec,bx,unitAt,hj]
        · simp [vec,bx,unitAt,e]
      rw [ev,←sub_add_sub_cancel _ (Delta P i (vec s)),step,ih,sub_add_cancel]
  have ev : vec (univ.filter (fun j => v j)) = v := by
    funext j; simp [vec]
  have eq := intg (univ.filter (fun j => v j))
  rw [ev] at eq
  have b (x : Wire ι) : bx x zero = x ∧ bx zero x = x := by
    constructor <;> funext j <;> simp [bx,zero]
  simp only [Delta,(b _).1,(b _).2] at eq ⊢
  change _ = L v
  rw [← eq]
  ring

def slice (f : Wire (Wire ι)) (i j : ι) (t : Wire ι) :=
  ∑ x, if x i && x j then sg (f x ^^ dot t x) else (0:ℤ)

def raw (f : Wire (Wire ι)) (t : Wire ι) := plain (bx f (lin t false))

theorem second (f : Wire (Wire ι)) (i j : ι) (t : Wire ι) :
    raw f (bx (unitAt i) (bx (unitAt j) t)) - raw f (bx (unitAt j) t) -
      (raw f (bx (unitAt i) t) - raw f t) = 4 * slice f i j t := by
  have u (i : ι) (t x : Wire ι) : dot (bx (unitAt i) t) x = (x i ^^ dot t x) := by
    rw [dot_comm _ x,(dot_linear x).xor,dot_comm x (unitAt i),dot_unit,dot_comm x t]
  unfold raw plain score slice
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro x _
  simp only [bx,lin,u,Bool.xor_false]
  cases f x <;> cases x i <;> cases x j <;> cases dot t x <;> decide
/-- The hypothesis concerns only ordinary Walsh sums on codimension two slices. -/
def OddSlices (f : Wire (Wire ι)) (q : ℕ) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ t, ∃ z : ℤ, slice f i j t = 2^q * z ∧ (z : F) = 1

theorem fromSlices {f : Wire (Wire ι)} {q P} (h : OddSlices f q)
    (layer : Layer f (q+2) P) : Hessian P := by
  intro t i j hij
  obtain ⟨z,sz,hz⟩ := h i j hij t
  obtain ⟨a,xa,ha⟩ := layer (bx (unitAt i) (bx (unitAt j) t)) false
  obtain ⟨b,xb,hb⟩ := layer (bx (unitAt j) t) false
  obtain ⟨c,xc,hc⟩ := layer (bx (unitAt i) t) false
  obtain ⟨d,xd,hd⟩ := layer t false
  have e := second f i j t
  unfold raw at e
  rw [xa,xb,xc,xd,sz,←mul_sub,←mul_sub,←mul_sub] at e
  have hz' : a-b-(c-d)=z := by
    apply mul_left_cancel₀ (pow_ne_zero (q+2) (by decide : (2:ℤ)≠0))
    rw [e,pow_add]
    ring
  unfold Delta
  rw [←ha,←hb,←hc,←hd,←Int.cast_sub,←Int.cast_sub,←Int.cast_sub,hz',hz]

/-- Complete conditional theorem from a two-coordinate slice condition to
    the lower bound for unrestricted circuits. -/
theorem slice_lower [Nonempty ι] {m k q : ℕ} {W} {f}
    (r : Run (Aff ι) m W) (out : W f)
    (n : Fintype.card ι = k+(q+2)+1) (he : Even (Fintype.card ι))
    (h : OddSlices f q) : k+2 ≤ m := by
  by_contra bad
  obtain ⟨P,layer⟩ := automaticLayer r (by omega : m ≤ k+1) out n
  exact bad (obstruction r out n he layer (integrate (fromSlices h layer)))

theorem quartic_bound {m q : ℕ} (pos : q>0) {W} {f}
    (r : Run (Aff (Fin (4*q+2))) m W) (out : W f)
    (h : OddSlices f q) : 3*q+1 ≤ m := by
  have he : Even (Fintype.card (Fin (4*q+2))) := by
    rw [Fintype.card_fin]
    exact ⟨2*q+1,by omega⟩
  have n : Fintype.card (Fin (4*q+2)) = (3*q-1)+(q+2)+1 := by
    rw [Fintype.card_fin]; omega
  have u := slice_lower r out n he h
  omega

#print axioms propagate
#print axioms first
#print axioms affine_div
#print axioms leading
#print axioms hasPeriod
#print axioms noPeriod
#print axioms obstruction
#print axioms automaticLayer
#print axioms integrate
#print axioms second
#print axioms fromSlices
#print axioms slice_lower
#print axioms quartic_bound
end
end C07Quartic
