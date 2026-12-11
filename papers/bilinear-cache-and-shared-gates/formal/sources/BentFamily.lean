import Normalize

/-! An explicit cubic bent construction attaining the nonquadratic lower
bound in every even dimension at least six, in the original raw gate model. -/
namespace C03BentFamily
open C01 C02Quadratic C03Normalize

def coord : (n : Nat) → Nat → Wire (Cube n)
  | 0, _, _ => false
  | _+1, 0, (b,_) => b
  | n+1, j+1, (_,x) => coord n j x

theorem coord_aff (n i) : Aff n (coord n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    cases i with
    | zero => exact ⟨true,zero,(affClosed _).nil,by intro b x; cases b <;> rfl⟩
    | succ i => exact ⟨false,_,ih i,by intro b x;simp [coord]⟩

abbrev v := coord 6
def seed : Wire (Cube 6) :=
  bx (ba (v 0) (bx (v 1) (ba (v 2) (v 4))))
    (bx (ba (v 2) (v 3)) (ba (v 4) (v 5)))

theorem seed_can : Can (Aff 6) 4 seed := by
  let U := adjoin (Aff 6) (ba (v 2) (v 4))
  have cs := adjoinClosed (affClosed 6) (ba (v 2) (v 4))
  have cv (i) : U (v i) := Or.inl (coord_aff 6 i)
  have u1 : U (bx (v 1) (ba (v 2) (v 4))) := Or.inr ⟨_,coord_aff 6 1,rfl⟩
  have a := raw_product cs (cv 0) u1
  have b := raw_product cs (cv 2) (cv 3)
  have c := raw_product cs (cv 4) (cv 5)
  obtain ⟨T,rr,he⟩ := canXor cs a (canXor cs b c)
  exact ⟨T,Run.next (coord_aff 6 2) (coord_aff 6 4) rr,he⟩

def lin : (n : Nat) → Cube n → Bool → Wire (Cube n)
  | 0, _, c, _ => c
  | n+1, (t,u),c,(b,x) => (t && b) ^^ lin n u c x

theorem lin_rep {n} (f : Wire (Cube n)) (hf : Aff n f) :
    ∃ u c, f = lin n u c := by
  induction n with
  | zero => exact ⟨(),f (),by funext x; cases x; rfl⟩
  | succ n ih =>
    obtain ⟨t,g,hg,e⟩ := hf
    obtain ⟨u,c,rfl⟩ := ih g hg
    exact ⟨(t,u),c,by funext ⟨b,x⟩; exact e b x⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem seed_bent (f : Wire (Cube 6)) (hf : Aff 6 f) : |bias (bx seed f)| = (2:Int)^3 := by
  obtain ⟨⟨a,b,c,d,e,f,⟨⟩⟩,g,rfl⟩ := lin_rep f hf
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem seed_nonquadratic : ¬ Quadratic 6 seed := by
  let e₁ : Cube 6 := (true,false,false,false,false,false,())
  let e₂ : Cube 6 := (false,false,true,false,false,false,())
  let e₃ : Cube 6 := (false,false,false,false,true,false,())
  intro h
  obtain ⟨b,hb⟩ := diff_aff (h e₁) e₂
  have constant := (hb (origin 6)).trans (hb e₃).symm
  exact (by decide : dif e₂ (dif e₁ seed) (origin 6) ≠ dif e₂ (dif e₁ seed) e₃) constant

def extend {n} (f : Wire (Cube n)) : Wire (Cube (n+2))
  | (x,y,rest) => (x && y) ^^ f rest

theorem extend_can {n k} {f : Wire (Cube n)} (can : Can (Aff n) k f) :
    Can (Aff (n+2)) (k+1) (extend f) := by
  have tail := canPull can (drop n 2) (U:=Aff (n+2)) skipAff
  have eqn : extend f = bx (product n 2) (pull (drop n 2) f) := by
    funext ⟨x,y,v⟩; simp [extend,product,drop,pull,bx]
  rw [eqn,Nat.add_comm k 1]
  exact canXor (affClosed _) (productCan _ 1) tail

theorem extend_bent {n t} (f : Wire (Cube n))
    (hb : ∀ a, Aff n a → |bias (bx f a)| = (2:Int)^t)
    (a : Wire (Cube (n+2))) (ha : Aff (n+2) a) :
    |bias (bx (extend f) a)| = (2:Int)^(t+1) := by
  obtain ⟨A,g,hg,eqA⟩ := ha
  obtain ⟨B,r,hr,eqB⟩ := hg
  have slice (h j : Bool) :
      (fun x => sgn (bx (extend f) a (h,j,x))) =
      fun x => factor true A B h j * sgn (bx f r x) := by
    funext x; simp only [bx,extend,eqA,eqB,factor,Bool.true_and,sgnXor];ring
  have eqn : bias (bx (extend f) a) = gauss true A B * bias (bx f r) := by
    change (total n _ + total n _) + (total n _ + total n _) = _
    rw [slice,slice,slice,slice,total_smul,total_smul,total_smul,total_smul]
    unfold gauss bias; ring
  have hg' : |gauss true A B|=2 := by cases A <;> cases B <;> decide
  rw [eqn,abs_mul,hg',hb r hr,pow_succ,mul_comm]

theorem extend_nonquadratic {n} (f : Wire (Cube n)) (hn : ¬Quadratic n f) :
    ¬Quadratic (n+2) (extend f) := by
  intro h
  apply hn
  intro d
  obtain ⟨A,g,hg,eqA⟩ := h (false,false,d)
  obtain ⟨B,r,hr,eqB⟩ := hg
  have eqn : dif d f = r := by
    funext x
    have h := eqA false (false,x)
    rw [eqB] at h
    simpa [dif,extend,shift,C01Lift.addMask] using h
  rwa [eqn]

def dim : Nat → Nat
  | 0 => 6
  | j+1 => dim j + 2

def family : (j : Nat) → Wire (Cube (dim j))
  | 0 => seed
  | j+1 => extend (family j)

theorem family_data (j : Nat) :
    dim j = (j+3)+(j+3) ∧ ¬Quadratic (dim j) (family j) ∧
    (∀ a, Aff (dim j) a → |bias (bx (family j) a)| = (2:Int)^(j+3)) ∧
    Can (Aff (dim j)) (j+4) (family j) := by
  induction j with
  | zero => exact ⟨rfl,seed_nonquadratic,seed_bent,seed_can⟩
  | succ j ih =>
    obtain ⟨eqn,hq,hb,hc⟩ := ih
    exact ⟨by simp only [dim,eqn];omega, extend_nonquadratic _ hq,
      fun a ha => by simpa only [Nat.succ_add] using extend_bent _ hb a ha,
      by simpa only [Nat.succ_add] using extend_can hc⟩

theorem family_exact (j : Nat) :
    Can (Aff (dim j)) (j+4) (family j) ∧
    ∀ k, Can (Aff (dim j)) k (family j) → j+4 ≤ k := by
  obtain ⟨h,hq,hb,hc⟩ := family_data j
  refine ⟨hc,?_⟩
  intro k can
  obtain ⟨a,ha,hw⟩ := nonquadratic_strict_witness _ hq can
  rw [hb a ha,h,pow_add] at hw
  by_contra! no
  have small := pow_le_pow_right₀ (a:=(2:Int)) (by decide) (show k≤j+3 by omega)
  have upper := mul_le_mul_of_nonneg_right small (show (0:Int)≤2^(j+3) by positivity)
  have pos : (0:Int)<2^(j+3) * 2^(j+3) := by positivity
  nlinarith only [upper,pos,hw]

#print axioms family_data
#print axioms family_exact
end C03BentFamily
