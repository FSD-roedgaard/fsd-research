import Attain

noncomputable section
namespace C04Geometry
open scoped BigOperators
set_option linter.unusedSectionVars false
abbrev Pairs (I F : Type*) := Raw I F × Raw I F
variable {F I T : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
variable [Fintype T] [DecidableEq T]

def affine (l m : Row I F) (c : F) (z : Pairs I F) := l z.1+m z.2+c

def free : Set (Pairs I F→F) := {u | ∃ l m c, u = affine l m c}

def extend (S : Set (Pairs I F→F)) (h : Pairs I F→F) : Set (Pairs I F→F) :=
  {u | ∃ w ∈ S, ∃ d : F, ∀ z, u z = w z+d*h z}

inductive Shared : Set (Pairs I F→F) → ℕ → (Pairs I F→T→F) → Prop where
  | read {S w} : (∀ j, (fun z => w z j) ∈ S) → Shared S 0 w
  | multiply {S w k u v} : u ∈ S → v ∈ S → Shared (extend S (u*v)) k w → Shared S (k+1) w

def affineOn (S : Set (Pairs I F→F)) (H : Finset (Pairs I F)) :=
  ∀ u ∈ S, ∃ l m c, ∀ z ∈ H, u z = affine l m c z

def represents (eqs : List (Eqn I F)) (a b : Raw I F) (H : Finset (Pairs I F)) :=
  ∀ z : Pairs I F, z ∈ H ↔ holds eqs a b z.1 z.2

def countHits (H : Finset (Pairs I F)) (target w : Pairs I F→T→F) : ℕ := by
  classical
  exact (H.filter (fun z => target z=w z)).card

def exactTarget (f : I → F → F) (C : I → T→F) (z : Pairs I F) := output f C 0 (fun _ => 0) z.1 z.2

theorem fixed_leaf (f : I → F → F) (C : I → T→F) (w : Pairs I F→T→F)
    (cap : I→ℕ) (hcap : ∀ i t, Nat.card {v : F // f i v=t} ≤ cap i)
    (eqs : List (Eqn I F)) (a b : Raw I F) (H : Finset (Pairs I F)) (hH : represents eqs a b H)
    (ha : ∀ j, ∃ l m c, ∀ z ∈ H, w z j = affine l m c z) :
    ∃ J : Finset I, J.card ≤ eqs.length ∧
      countHits H (exactTarget f C) w * Fintype.card (T→F) * Fintype.card (Raw I F)
        ≤ H.card * ∑ v : T→F, capProduct (dotL v) C J cap := by
  classical
  choose l m c he using ha
  let E : Raw I F →ₗ[F] (T→F) := -(LinearMap.pi m)
  let g (x : Raw I F) (j : T) := -(l j x + c j)
  let u := flatValues f C eqs a b E g
  have val (z : Domain eqs a b) : u z = exactTarget f C z.val - w z.val := by
    ext j
    have hz := he j z.val ((hH z.val).mpr z.property)
    rw [Pi.sub_apply,hz]
    simp [u,exactTarget,flatValues,output,yLinear,E,g,affine,LinearMap.pi_apply]
    ring
  obtain ⟨J,hJ,hw⟩ := peak_upper (T:=T) eqs
  have h := hw a b f C E g cap hcap
  change hits u * _ * _ ≤ _ at h
  have dc : Fintype.card (Domain eqs a b) = H.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => (hH z).symm)
  have hc : hits u = countHits H (exactTarget f C) w := by
    unfold hits countHits
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      have hh := (Finset.mem_filter.mp hz).2
      rw [val,sub_eq_zero] at hh
      exact Finset.mem_filter.mpr ⟨(hH _).mpr z.property,hh⟩
    · intro z hz z' hz' eq
      exact Subtype.ext eq
    · intro z hz
      obtain ⟨hz,hh⟩ := Finset.mem_filter.mp hz
      let z' : Domain eqs a b := ⟨z,(hH _).mp hz⟩
      refine ⟨z',Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      rw [val,sub_eq_zero]
      exact hh
  exact ⟨J,hJ,by simpa [hc,dc] using h⟩

private theorem cards {Z : Type*} (u : Z→F) (H : Finset Z) [DecidableEq F] :
    (∑ t : F, (H.filter (fun z => u z=t)).card) = H.card := by
  simpa using (Finset.sum_card_fiberwise_eq_card_filter H Finset.univ u)

theorem shared_on (f : I → F → F) (C : I → T→F) (cap : I→ℕ)
    (hcap : ∀ i t, Nat.card {v : F // f i v=t} ≤ cap i)
    {S : Set (Pairs I F→F)} {w : Pairs I F→T→F} {k : ℕ} (prog : Shared S k w)
    (K N : ℕ) (hN : ∀ J : Finset I, J.card ≤ K → ∑ v : T→F, capProduct (dotL v) C J cap ≤ N)
    (eqs : List (Eqn I F)) (a b : Raw I F) (H : Finset (Pairs I F)) (hH : represents eqs a b H)
    (ha : affineOn S H) (bound : k+eqs.length ≤ K) :
    countHits H (exactTarget f C) w * Fintype.card (T→F) * Fintype.card (Raw I F) ≤ H.card*N := by
  classical
  induction prog generalizing eqs a b H with
  | read hread =>
    obtain ⟨J,hJ,h⟩ := fixed_leaf f C _ cap hcap eqs a b H hH (fun j => ha _ (hread j))
    exact h.trans (Nat.mul_le_mul_left _ (hN J (hJ.trans (by simpa using bound))))
  | @multiply S w k u v hu hv hrun ih =>
    obtain ⟨l,m,c,he⟩ := ha _ hu
    obtain ⟨l',m',c',he'⟩ := ha _ hv
    let A (t : F) := H.filter (fun z => u z=t)
    have one (t : F) : countHits (A t) (exactTarget f C) w * Fintype.card (T→F) *
        Fintype.card (Raw I F) ≤ (A t).card*N := by
      by_cases hne : (A t).Nonempty
      · obtain ⟨d,hd⟩ := hne
        have hd' := Finset.mem_filter.mp hd
        let rows := (l,m)::eqs
        apply ih rows d.1 d.2 (A t)
        · intro z
          constructor
          · intro hz e hmem
            obtain ⟨hz,hut⟩ := Finset.mem_filter.mp hz
            rcases List.mem_cons.mp hmem with rfl | old
            · have hh := he z hz
              have hh' := he d hd'.1
              dsimp [affine] at hh hh'
              linear_combination -hh + hh' + hut - hd'.2
            · exact ((hH z).mp hz e old).trans (((hH d).mp hd'.1 e old).symm)
          · intro hz
            have hparent : z ∈ H := (hH z).mpr (fun e old =>
              (hz e (List.mem_cons_of_mem _ old)).trans ((hH d).mp hd'.1 e old))
            refine Finset.mem_filter.mpr ⟨hparent,?_⟩
            have hh := hz (l,m) (List.mem_cons_self)
            simpa [he z hparent,he d hd'.1,affine,hh] using hd'.2
        · rintro h ⟨p,hp,α,hh⟩
          obtain ⟨v₁,v₂,v₃,hp'⟩ := ha _ hp
          refine ⟨v₁+(α*t) • l',v₂+(α*t) • m',v₃+(α*t)*c',?_⟩
          intro z hz
          obtain ⟨hz,hut⟩ := Finset.mem_filter.mp hz
          simp [hh z,hp' z hz,Pi.mul_apply,hut,he' z hz,affine]
          ring
        · simpa [rows,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
      · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [hempty,countHits]
    have count : (∑ t, countHits (A t) (exactTarget f C) w) = countHits H (exactTarget f C) w := by
      unfold countHits
      have hh (t : F) : (A t).filter (fun z => exactTarget f C z=w z) =
          (H.filter (fun z => exactTarget f C z=w z)).filter (fun z=>u z=t) := by
        ext z
        simp [A,and_left_comm,and_comm,and_assoc]
      simp_rw [hh]
      exact cards _ _
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => one t)
    simpa only [← Finset.sum_mul,count,show (∑ t, (A t).card)=H.card from cards _ _] using total

#print axioms shared_on
end C04Geometry
