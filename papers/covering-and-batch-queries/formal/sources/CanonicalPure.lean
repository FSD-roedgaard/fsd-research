import ResidualJoin
import PolarTransport
import PolarCase200Q29
import PolarCase201Q29
import PolarCase210Q29
import PolarCase211Q29
import PolarCase220Q29
import PolarCase221Q29
import PolarCase230Q29
import PolarCase231Q29
import PolarCase300Q27
import PolarCase301Q27
import PolarCase310Q27
import PolarCase311Q27
import PolarCase320Q27
import PolarCase321Q27
import PolarCase400Q22
import PolarCase401Q22
import PolarCase410Q22
import PolarCase411Q22
import PolarCase500Q6
import PolarCase500Q9
import PolarCase501Q6
import PolarCase501Q9
namespace C03PureFive
open C01 C03DomainHelper C03FiveFormal C03Residual

/-- One arbitrary Boolean cell on any canonical five-pair quadratic level
cannot give one fresh AND for every scalar parity query. -/
theorem canonical_no_helper (w s : Nat) (e : Bool) (lo : 2≤w) (hi : w≤5) (hs : s≤5-w)
    (h : Dom w s e → Bool) :
    ¬∀ q : Nat, q<32 → Can (withCache (RawOn (@project w s e)) [h]) 1 (C03FiveFormal.query q) := by
  intro all
  have obtainForm (q : Nat) (mem : q ∈ selected w) (lim : q<32) :=
    extract q h (selected_hard w s q e lo hi hs mem) (all q lim)
  have weights : w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rcases weights with rfl | rfl | rfl | rfl
  · obtain ⟨a,b,r,A⟩ := obtainForm 5 (by decide) (by decide)
    obtain ⟨c,d,t,B⟩ := obtainForm 24 (by decide) (by decide)
    have one := subtract A B
    have shifts : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
    rcases shifts with rfl | rfl | rfl | rfl
    · cases e with
      | false => exact C03PolarTransport.raw2 PolarCase200Q29.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw2 PolarCase201Q29.cert _ _ _ _ _ one
    · cases e with
      | false => exact C03PolarTransport.raw2 PolarCase210Q29.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw2 PolarCase211Q29.cert _ _ _ _ _ one
    · cases e with
      | false => exact C03PolarTransport.raw2 PolarCase220Q29.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw2 PolarCase221Q29.cert _ _ _ _ _ one
    · cases e with
      | false => exact C03PolarTransport.raw2 PolarCase230Q29.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw2 PolarCase231Q29.cert _ _ _ _ _ one
  · obtain ⟨a,b,r,A⟩ := obtainForm 9 (by decide) (by decide)
    obtain ⟨c,d,t,B⟩ := obtainForm 18 (by decide) (by decide)
    have one := subtract A B
    have shifts : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases shifts with rfl | rfl | rfl
    · cases e with
      | false => exact C03PolarTransport.raw3 PolarCase300Q27.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw3 PolarCase301Q27.cert _ _ _ _ _ one
    · cases e with
      | false => exact C03PolarTransport.raw3 PolarCase310Q27.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw3 PolarCase311Q27.cert _ _ _ _ _ one
    · cases e with
      | false => exact C03PolarTransport.raw3 PolarCase320Q27.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw3 PolarCase321Q27.cert _ _ _ _ _ one
  · obtain ⟨a,b,r,A⟩ := obtainForm 3 (by decide) (by decide)
    obtain ⟨c,d,t,B⟩ := obtainForm 21 (by decide) (by decide)
    have one := subtract A B
    have shifts : s=0 ∨ s=1 := by omega
    rcases shifts with rfl | rfl
    · cases e with
      | false => exact C03PolarTransport.raw4 PolarCase400Q22.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw4 PolarCase401Q22.cert _ _ _ _ _ one
    · cases e with
      | false => exact C03PolarTransport.raw4 PolarCase410Q22.cert _ _ _ _ _ one
      | true => exact C03PolarTransport.raw4 PolarCase411Q22.cert _ _ _ _ _ one
  · obtain ⟨a,b,r,A⟩ := obtainForm 3 (by decide) (by decide)
    obtain ⟨c,d,t,B⟩ := obtainForm 5 (by decide) (by decide)
    have one := subtract A B
    obtain ⟨i,j,k,C⟩ := obtainForm 10 (by decide) (by decide)
    have two := subtract A C
    have shifts : s=0 := by omega
    subst s
    cases e with
    | false => exact C03PolarTransport.raw5 PolarCase500Q6.cert PolarCase500Q9.cert _ _ _ _ _ _ _ _ one two
    | true => exact C03PolarTransport.raw5 PolarCase501Q6.cert PolarCase501Q9.cert _ _ _ _ _ _ _ _ one two

#print axioms canonical_no_helper
end C03PureFive
