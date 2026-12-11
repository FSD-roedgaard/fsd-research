import Pivot

namespace C03.SixFromFive
open C03.Collision C03.Decoder C03.Restrict C03.Pivot C03.Actual

abbrev Y := C01.Cube 10
def domain (c : C01.Cube 5) (a : Y → Bool) (e : Bool) (y : Y) := xor (C01.pairQ 5 c y) (a y)=e

def rawOn (D : Y → Prop) (f : Subtype D → Bool) :=
  ∃ g : Y → Bool, C01.Aff 10 g ∧ ∀y, f y = g y.1

theorem rawClosed (D : Y → Prop) : C01.Closed (rawOn D) where
  nil := ⟨C01.zero,(C01.affClosed _).nil,fun _ => rfl⟩
  xor := by
    rintro f g ⟨a,ha,F⟩ ⟨b,hb,G⟩
    exact ⟨C01.bx a b,(C01.affClosed _).xor ha hb,fun y => congrArg₂ xor (F y) (G y)⟩

def aff5 : AffFamily Y where
  mem := C01.Aff 10
  const := C03.Actual.const_aff 10
  add := (C01.affClosed 10).xor

theorem signal_cast (D : Y → Prop) {p a : Y → Bool} (h : OneSignal aff5 D p a) :
    C01.withCache (rawOn D) [fun y => p y.1] (fun y => a y.1) := by
  obtain ⟨b,hb,u,e⟩ := h
  cases u
  · left
    exact ⟨b,hb,fun y => by simpa using e y.1 y.2⟩
  · right
    exact ⟨fun y => b y.1,⟨b,hb,fun _ => rfl⟩,funext (fun y => by simpa [C01.bx] using e y.1 y.2)⟩

/-- No single advice bit can answer the whole five-pair family in one
AND on any affinely shifted level whose defining mask has weight at least two. -/
def FiveLevel := ∀ (v : C01.Cube 5), 2 ≤ C01.active 5 v → ∀ (g : Y → Bool),
  C01.Aff 10 g → ∀ (e : Bool), ∀ p : Subtype (domain v g e) → Bool,
  ¬∀ c : C01.Cube 5, C01.Can (C01.withCache (rawOn (domain v g e)) [p]) 1
        (fun y => C01.pairQ 5 c y.1)

theorem origin_all (m : Nat) (c : C01.Cube m) : C01.pairQ m c (C01.origin _) = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨i,t⟩ := c
    change xor (i && false && false) (C01.pairQ m t (C01.origin _))=false
    rw [ih]
    cases i <;> rfl

theorem embedded_level (five : FiveLevel) (p t u : X → Bool)
    (run : ∀ v, C01.Can (C01.withCache (C01.Aff 12) [p,t,u]) 1 (C01.pairQ 6 v))
    (v : C01.Cube 6) (h : H) (site : Site 5) (a b : Y → Bool)
    (ha : C01.Aff 10 a) (hb : C01.Aff 10 b) (ab : ∀ x, (a x && b x)=false)
    (weight : 2 ≤ C01.active 5 (erase site v))
    (hh : ∀y, h.1 (insert site (a y) (b y) y)=false) :
    LevelBlock raw (centeredBank p t u) (C01.pairQ 6 v) h := by
  intro d e k l first last indep known
  let phi (y : Y) := insert site (a y) (b y) y
  let g (y : Y) := d.1 (phi y)
  let D := domain (erase site v) g e
  have pull (r : H) : aff5.mem (fun y => raw.ev r (phi y)) :=
    insert_pull site a b ha hb r.1 r.2.1
  have rc : ∀y, D y → ev raw (centeredBank p t u) first (phi y)=k ∧ ev raw (centeredBank p t u) last (phi y)=l := by
    intro y hy
    apply known (phi y) (hh y)
    change xor (C01.pairQ 6 v (insert site (a y) (b y) y)) (g y)=e
    rw [insert_query site v _ _ (ab y) y]
    exact hy
  let goals (c : C01.Cube 5) := C01.pairQ 6 (put site c)
  have realgates : ∀ c, ∃ A B E : Wire H, ∀x,
      goals c x = xor ((ev raw (centeredBank p t u) A x) && (ev raw (centeredBank p t u) B x))
                      (ev raw (centeredBank p t u) E x) :=
    fun c => gate_from_circuit p t u _ (origin_all _ _) (run _)
  obtain ⟨helper,all⟩ := family_restriction raw (centeredBank p t u) aff5 D phi pull first last indep k l rc goals realgates
  apply five (erase site v) weight g (pull d) e (fun y => helper y.1)
  intro c
  obtain ⟨s1,s2,s3,s1a,s2a,s3a,E⟩ := all c
  apply (C01.one_gate_form (C01.cacheClosed (rawClosed D) [fun y => helper y.1]) _).mpr
  right
  refine ⟨_,_,_,signal_cast D s1a,signal_cast D s2a,signal_cast D s3a,funext ?_⟩
  intro y
  have he := E y.1 y.2
  change C01.pairQ 6 (put site c) (insert site (a y.1) (b y.1) y.1) = _ at he
  rw [insert_query _ _ _ _ (ab y.1) _,erase_put] at he
  exact he.trans (Bool.xor_comm _ _)

def dropSingle (i : Fin 8) : Site 5 :=
  if C02Slice.selected i=33 then .tail (.head 4) else .head 5
theorem single_weight : ∀i : Fin 8,
    2 ≤ C01.active 5 (erase (dropSingle i) (C02Slice.mask (C02Slice.selected i))) := by decide

/-- Actual six-pair unrestricted circuits are impossible on the sole
assumption of the precise five-pair level statement above. -/
theorem six_from_five_level (five : FiveLevel) (p t u : X → Bool) :
    ¬ ∀ c : C01.Cube 6, C01.Can (C01.withCache (C01.Aff 12) [p,t,u]) 1 (C01.pairQ 6 c) := by
  intro run
  apply actual_six_conditional p t u (fun i => run _)
  · intro i
    exact embedded_level five p t u run _ raw.z (dropSingle i) C01.zero C01.zero
      (C01.affClosed _).nil (C01.affClosed _).nil (fun _ => rfl) (single_weight i) (fun _ => rfl)
  · intro i j diff h
    let v := C01Lift.addMask 6 (C02Slice.mask (C02Slice.selected i)) (C02Slice.mask (C02Slice.selected j))
    change LevelBlock raw (centeredBank p t u) (C01.bx (C02Slice.query i) (C02Slice.query j)) h
    unfold C02Slice.query
    rw [C01Lift.pair_xor]
    obtain ⟨site,a,b,ha,hb,ab,hh⟩ := pivot (m := 5) h.1 h.2.1 h.2.2
    have before : 2 < C01.active 6 v := C02Slice.far i j diff
    have after := erase_weight site v
    change C01.active 6 v ≤ C01.active 5 (erase site v)+1 at after
    exact embedded_level five p t u run v h site a b ha hb ab (by omega) hh

#print axioms six_from_five_level
end C03.SixFromFive
