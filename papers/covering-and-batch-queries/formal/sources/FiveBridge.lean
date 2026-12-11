import Flat
import SixFromFive

namespace C03FiveBridge
open C01 C02Compile C03DomainHelper HammingUpper Finset
open scoped BigOperators

def CanonicalExclusion := ∀ (w s : Nat) (e : Bool), 2≤w → w≤5 → s≤5-w →
    ∀ h : Wire (C03FiveFormal.Dom w s e), ¬ ∀ q : Fin 32,
      Can (withCache (RawOn C03FiveFormal.project) [h]) 1 (C03FiveFormal.query q.val)

theorem rawOn_closed {X : Type} {n} (π : X → Cube n) : Closed (RawOn π) := by
  constructor
  · exact ⟨zero,(affClosed _).nil,rfl⟩
  · rintro f g ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩; exact ⟨bx a b,(affClosed _).xor ha hb,rfl⟩

theorem raw_pull (d a b : Flags) (e : I ≃ I) (g : Wire (Cube 10)) (hg : Aff 10 g) :
    ∃ j : Wire (Cube 10), Aff 10 j ∧ ∀ z : Nat,
      j (C03FiveFormal.raw 10 z) = g (pack 5 (transform d a b e (sep z))) := by
  have aff : affine (fun p => enc (g (pack 5 p))) := raw_affine 5 g hg
  obtain ⟨j,hj,rep⟩ := flat_affine (affine_transform d a b e _ aff)
  exact ⟨j,hj,fun z => (rep z).trans (dec_enc _)⟩

theorem five_from_canonical (no : CanonicalExclusion) : C03.SixFromFive.FiveLevel := by
  classical
  intro mask hweight g hg answer h runs
  let d := coord 5 mask
  obtain ⟨v0,u,t,hg0⟩ := raw_affine 5 g hg
  let a : Flags := fun i => dec (u i)
  let b : Flags := fun i => dec (t i)
  let f := fun i => kind (d i) (a i) (b i)
  let w := countKind f 0
  let s := countKind f 1
  have hw : w = active 5 mask := active_count mask a b
  have ws : w+s≤5 := by have htot := total_counts f; change w+s+countKind f 2 = 5 at htot; omega
  obtain ⟨e,v,_,levels,queries⟩ := canonicalize d a b
  let ans := dec (enc answer - (v + v0))
  let X := C03FiveFormal.Dom w s ans
  let D := C03.SixFromFive.domain mask g answer
  let mapRaw (z : Nat) := pack 5 (transform d a b e (sep z))
  have lval (z : P) : enc (pairQ 5 mask (pack 5 z) ^^ g (pack 5 z)) = level d a b z + v0 := by
    rw [enc_xor,← mask_coord 5 mask,qpack,hg0]
    simp only [d,a,b,enc_dec,level,Finset.sum_add_distrib]
    ring
  have inD (z : X) : D (mapRaw z.val) := by
    change (pairQ 5 mask (mapRaw z.val) ^^ g (mapRaw z.val)) = answer
    have eqn := lval (transform d a b e (sep z.val))
    rw [levels] at eqn
    change _ = (normal w s (sep z.val) + v) + v0 at eqn
    rw [level_match ws ans z] at eqn
    dsimp only [ans] at eqn
    rw [enc_dec] at eqn
    have hh : (enc answer - (v+v0) + v) + v0 = enc answer := by ring
    have h1 := congrArg dec (eqn.trans hh)
    simpa only [dec_enc,mapRaw] using h1
  let φ (z : X) : Subtype D := ⟨mapRaw z.val,inD z⟩
  let store : Wire X := pull φ h
  let S : Wire X → Prop := withCache (RawOn C03FiveFormal.project) [store]
  have cs : Closed S := cacheClosed (rawOn_closed _) _
  have rawOcc (r : Wire (Subtype D)) (hr : C03.SixFromFive.rawOn D r) :
      RawOn C03FiveFormal.project (pull φ r) := by
    obtain ⟨g',hg',he⟩ := hr
    obtain ⟨j,hj,hh⟩ := raw_pull d a b e g' hg'
    refine ⟨j,hj,funext (fun z => ?_)⟩
    exact (hh z.val).trans (he (φ z)).symm
  have initial (r : Wire (Subtype D)) (hr : withCache (C03.SixFromFive.rawOn D) [h] r) :
      S (pull φ r) := by
    rcases hr with h0|⟨p,hp,rfl⟩
    · exact Or.inl (rawOcc r h0)
    · exact Or.inr ⟨pull φ p,rawOcc p hp,rfl⟩
  apply no w s ans (hw ▸ hweight) (by omega) (by omega) store
  intro q
  let c : Flags := fun i => numMask q.val (e.symm i)
  obtain ⟨diff,hd,eqn⟩ := queries c
  obtain ⟨j,hj,rep⟩ := flat_affine hd
  let fix : Wire X := pull C03FiveFormal.project j
  have hfix : S fix := Or.inl ⟨j,hj,rfl⟩
  have on := canPull (runs (maskOf 5 c)) φ initial
  have corrected := freeShift cs on hfix
  have out : bx fix (pull φ (fun y : Subtype D => pairQ 5 (maskOf 5 c) y.val)) = C03FiveFormal.query q.val := by
    funext z
    have oq := qpack 5 c (transform d a b e (sep z.val))
    change _ = query c (transform d a b e (sep z.val)) at oq
    rw [eqn] at oq
    simp only [c,e.symm_apply_apply] at oq
    rw [← target_match q.val z.val] at oq
    have r := rep z.val
    change (j (C03FiveFormal.raw 10 z.val) ^^ pairQ 5 (maskOf 5 c) (mapRaw z.val)) =
      C03FiveFormal.target q.val z.val
    rw [r,← dec_enc (pairQ 5 (maskOf 5 c) (mapRaw z.val))]
    change (dec (diff (sep z.val)) ^^ dec (enc (pairQ 5 (maskOf 5 c) (pack 5 (transform d a b e (sep z.val)))))) = _
    rw [oq,dec_add,dec_enc]
    cases diffVal : dec (diff (sep z.val)) <;> cases C03FiveFormal.target q.val z.val <;> decide
  exact out ▸ corrected

#print axioms five_from_canonical
end C03FiveBridge
