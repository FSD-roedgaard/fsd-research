import Restriction
import SliceObstruction

namespace C03.Actual
open C03.Collision C03.Decoder C03.Restrict
abbrev X := C01.Cube 12
abbrev H := {f : X → Bool // C01.Aff 12 f ∧ f (C01.origin 12)=false}

def raw : Raw X H where
  z := ⟨C01.zero,(C01.affClosed 12).nil,rfl⟩
  add u v := ⟨C01.bx u.1 v.1,(C01.affClosed 12).xor u.2.1 v.2.1,by simp [C01.bx,u.2.2,v.2.2]⟩
  ev h x := h.1 x
  zero_eval _ := rfl
  add_eval _ _ _ := rfl

theorem const_aff (n : Nat) (b : Bool) : C01.Aff n (fun _ => b) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨false,_,ih,fun _ _ => by simp⟩

def center (f : X → Bool) (hf : C01.Aff 12 f) : H :=
  ⟨fun x => xor (f x) (f (C01.origin 12)),(C01.affClosed 12).xor hf (const_aff _ _),by simp⟩

def pack (a b c : Bool) : V := (if a then 1 else 0) ^^^ (if b then 2 else 0) ^^^ (if c then 4 else 0)
def bank (p t s : X → Bool) (x : X) := pack (p x) (t x) (s x)
def centeredBank (p t s : X → Bool) (x : X) := bank p t s x ^^^ bank p t s (C01.origin 12)

theorem dot_pack : ∀ a b c d e f : Bool, dot (pack a b c) (pack d e f) =
    xor (if a then d else false) (xor (if b then e else false) (if c then f else false)) := by decide

theorem parity_pack (p t s : X → Bool) (j : C01.Cube 3) (x : X) :
    C01.cacheParity [p,t,s] j x = dot (pack j.1 j.2.1 j.2.2.1) (bank p t s x) := by
  obtain ⟨a,b,c,⟨⟩⟩ := j
  unfold bank
  rw [dot_pack]
  cases a <;> cases b <;> cases c <;> simp [C01.cacheParity,C01.bx,C01.zero,Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]

theorem signal_repr (p t s f : X → Bool) (hf : C01.withCache (C01.Aff 12) [p,t,s] f) :
    ∃ u : Wire H, ∃ a : Bool, ∀ x, f x = xor (ev raw (centeredBank p t s) u x) a := by
  obtain ⟨g,j,hg,rfl⟩ := (C01.span_iff _ _ _).mp hf
  let v := pack j.1 j.2.1 j.2.2.1
  refine ⟨(center g hg,v),xor (g (C01.origin 12)) (dot v (bank p t s (C01.origin 12))),?_⟩
  intro x
  change xor (g x) (C01.cacheParity [p,t,s] j x) = _
  rw [parity_pack]
  change xor (g x) (dot v (bank p t s x)) =
    xor (xor (xor (g x) (g (C01.origin 12))) (dot v ((bank p t s x) ^^^ (bank p t s (C01.origin 12)))))
      (xor (g (C01.origin 12)) (dot v (bank p t s (C01.origin 12))))
  rw [dot_arg_add]
  cases g x <;> cases g (C01.origin 12) <;> cases dot v (bank p t s x) <;> cases dot v (bank p t s (C01.origin 12)) <;> rfl

/-- Pass from the C01 circuit relation, with an arbitrary physical three-cell
bank and any affine offsets, to the actual homogeneous one-gate equation. -/
theorem gate_from_circuit (p t s q : X → Bool) (hq : q (C01.origin 12)=false)
    (run : C01.Can (C01.withCache (C01.Aff 12) [p,t,s]) 1 q) :
    ∃ a b d : Wire H, ∀x, q x = xor ((ev raw (centeredBank p t s) a x) && (ev raw (centeredBank p t s) b x))
                                    (ev raw (centeredBank p t s) d x) := by
  let CC := centeredBank p t s
  have ha : ∀ r, raw.ev r (C01.origin 12)=false := fun r => r.2.2
  have hc : CC (C01.origin 12)=0 := by simp [CC,centeredBank]
  have zero' : ∀ x, ev raw CC (nullWire raw) x=false := ev_null raw CC
  rcases (C01.one_gate_form (C01.cacheClosed (C01.affClosed 12) [p,t,s]) q).mp run with free|nonlin
  · obtain ⟨d,e,F⟩ := signal_repr p t s q free
    obtain ⟨d',out⟩ := recenter_offsets raw CC q (C01.origin 12) ha hc hq
      (nullWire raw) (nullWire raw) d false false e (by intro x; rw [zero' x]; simpa using F x)
    exact ⟨_,_,d',out⟩
  · obtain ⟨a,b,d,aa,bb,dd,Hq⟩ := nonlin
    obtain ⟨la,ca,ea⟩ := signal_repr p t s a aa
    obtain ⟨lb,cb,eb⟩ := signal_repr p t s b bb
    obtain ⟨ld,cd,ed⟩ := signal_repr p t s d dd
    apply (show (∃ d' : Wire H, ∀ x, q x = xor ((ev raw CC la x) && (ev raw CC lb x)) (ev raw CC d' x)) → _ from
      fun ⟨w,hw⟩ => ⟨la,lb,w,hw⟩)
    apply recenter_offsets raw CC q (C01.origin 12) ha hc hq la lb ld ca cb cd
    intro x
    rw [Hq]
    change xor (d x) ((a x) && (b x)) = _
    rw [ea,eb,ed,Bool.xor_comm]

theorem origin_target : ∀ i : Fin 8, C02Slice.query i (C01.origin 12) = false := by decide

/-- Only the two quadratic-level interfaces remain external; the gate
semantics and homogeneous flat exclusions are derived from C01 circuit proofs. -/
theorem actual_six_conditional (p t s : X → Bool)
    (run : ∀ i, C01.Can (C01.withCache (C01.Aff 12) [p,t,s]) 1 (C02Slice.query i))
    (individual : ∀i, LevelBlock raw (centeredBank p t s) (C02Slice.query i) raw.z)
    (pair : ∀ i j : Fin 8, i≠j → ∀h, LevelBlock raw (centeredBank p t s)
      (fun x => xor (C02Slice.query i x) (C02Slice.query j x)) h) : False := by
  apply eight_gate_obstruction raw (centeredBank p t s) C02Slice.query
  · intro i; exact gate_from_circuit p t s _ (origin_target i) (run i)
  · intro i a d h
    have nf := C01.pairNoFlat 6 _ 1 (C02Slice.heavy i)
    apply nf (C01.origin 12) [a.1] (by simp) (by intro l hl; exact List.mem_singleton.mp hl ▸ a.2.1) d.1 d.2.1
    intro x hx
    exact h x ((C01.cellHead hx).trans a.2.2)
  · exact individual
  · intro i j ne a b d h
    have nf : C01.NoFlat 2 (C01.bx (C02Slice.query i) (C02Slice.query j)) := by
      unfold C02Slice.query; rw [C01Lift.pair_xor]; exact C01.pairNoFlat _ _ _ (C02Slice.far i j ne)
    apply nf (C01.origin 12) [a.1,b.1] (by simp) (by
      intro l hl
      rcases List.mem_cons.mp hl with e|e
      · exact e ▸ a.2.1
      · exact List.mem_singleton.mp e ▸ b.2.1) d.1 d.2.1
    intro x hx
    exact h x ((C01.cellHead hx).trans a.2.2) ((C01.cellHead (C01.cellTail hx)).trans b.2.2)
  · exact pair

#print axioms actual_six_conditional
end C03.Actual
