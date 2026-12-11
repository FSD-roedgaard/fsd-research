import Std

namespace C03.Collision

abbrev V := BitVec 3
def dot (u v : V) : Bool :=
 xor (xor (u.getLsbD 0 && v.getLsbD 0) (u.getLsbD 1 && v.getLsbD 1))
     (u.getLsbD 2 && v.getLsbD 2)
def ind (u v : V) : Bool := u != 0 && v != 0 && u != v
def outer (u v w : V) : Bool := w != 0 && w != u && w != v && w != (u ^^^ v)

theorem or_preserves_basis : ∀ x y : Bool,
    (x || y) = (xor x y || y) ∧ (x || y) = (y || x) := by decide

theorem different_planes : ∀ u v w : V, ind u v → outer u v w → ind u (v ^^^ w) := by decide

theorem independent_recovery : ∀ u v : V, ind u v → ∃ k : V, ∀ a : V,
    a=0 ∨ a=u ∨ a=v ∨ a=k ∨ a=(u ^^^ v) ∨ a=(u ^^^ k) ∨
    a=(v ^^^ k) ∨ a=(u ^^^ v ^^^ k) := by decide

theorem dot_xor : ∀ a b z : V, dot (a ^^^ b) z = xor (dot a z) (dot b z) := by decide

theorem or_collision_identity : ∀ u v w : Bool,
    xor (u || v) (u || w) = ((!u) && (xor v w)) := by decide

theorem common_operand_level : ∀ u v w : Bool,
    xor (u || v) (u || w) = true → u = false ∧ xor v w = true := by decide

theorem address_level : ∀ u v : Bool, (u || v) = false → u=false ∧ v=false := by decide

theorem collision_on_domain {X : Type} (H : X → Prop) (q u u' v w : X → Bool)
    (aligned : ∀ x, H x → u x = u' x)
    (decoded : ∀ x, H x → q x = xor (u x || v x) (u' x || w x)) :
    ∀ x, H x → q x = true → u x = false ∧ xor (v x) (w x) = true := by
  intro x hx hq
  apply common_operand_level
  have step := decoded x hx
  rw [←aligned x hx] at step
  exact step.symm.trans hq

#print axioms independent_recovery
#print axioms collision_on_domain
end C03.Collision
