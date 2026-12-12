import Circuit

namespace Capacity
open Finset
open scoped Classical
noncomputable section

def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

instance wordFinite : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ _ (wordFinite n)

instance wordNonempty : (n : ℕ) → Nonempty (Word n)
  | 0 => ⟨()⟩
  | n+1 => ⟨(false, Classical.choice (wordNonempty n))⟩

theorem cardWord (n : ℕ) : Fintype.card (Word n) = 2^n := by
  induction n with
  | zero => simp [Word]
  | succ n ih =>
    change Fintype.card (Bool × Word n) = _
    rw [Fintype.card_prod,ih,Fintype.card_bool,pow_succ,mul_comm]

def join : (n : ℕ) → Word n → Word n → Word n
  | 0,_,_ => ()
  | n+1,(a,x),(b,y) => (a ^^ b,join n x y)

def chi : (n : ℕ) → Word n → Word n → ℝ
  | 0,_,_ => 1
  | n+1,(a,x),(b,y) => sign (a && b) * chi n x y

theorem chi_join (n) (a b x : Word n) :
    chi n (join n a b) x = chi n a x * chi n b x := by
  induction n with
  | zero => simp [chi]
  | succ n ih =>
    obtain ⟨a,i⟩:=a; obtain ⟨b,j⟩:=b; obtain ⟨x,k⟩:=x
    cases a <;> cases b <;> cases x <;> simp [join,chi,sign,ih]

theorem chi_comm (n) (a b : Word n) : chi n a b = chi n b a := by
  induction n with
  | zero => simp [chi]
  | succ n ih =>
    obtain ⟨a,i⟩:=a; obtain ⟨b,j⟩:=b
    simp only [chi,Bool.and_comm a b,ih i j]

theorem chi_sq (n) (a b : Word n) : (chi n a b)^2 = 1 := by
  induction n with
  | zero => simp [chi]
  | succ n ih =>
    obtain ⟨a,i⟩:=a; obtain ⟨b,j⟩:=b
    cases a <;> cases b <;> simp [chi,sign,mul_pow,ih]

theorem ortho (n) (a b : Word n) :
    (∑ x, chi n a x * chi n b x) = if a=b then (2:ℝ)^n else 0 := by
  induction n with
  | zero => cases a; cases b; simp [Word,chi]
  | succ n ih =>
    obtain ⟨a,i⟩:=a; obtain ⟨b,j⟩:=b
    change (∑ x : Bool × Word n, chi (n+1) (a,i) x * chi (n+1) (b,j) x) = @ite ℝ (((a,i) : Bool × Word n) = (b,j)) (Classical.propDecidable _) ((2:ℝ)^(n+1)) 0
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases a <;> cases b <;> by_cases e:i=j <;>
      simp [chi,sign,ih,e,pow_succ,sum_neg_distrib] <;> ring

def joint (n b) (u z : Word n × Word b) := chi n u.1 z.1 * chi b u.2 z.2

theorem joint_ortho (n b) (i j : Word n × Word b) :
    (∑ x, joint n b i x * joint n b j x) =
      if i=j then (Fintype.card (Word n × Word b) : ℝ) else 0 := by
  obtain ⟨a,u⟩:=i; obtain ⟨d,v⟩:=j
  rw [Fintype.sum_prod_type]
  simp only [joint, mul_mul_mul_comm (chi n a _) (chi b u _) (chi n d _) (chi b v _),
    ←mul_sum,←sum_mul,ortho,Fintype.card_prod,cardWord,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  by_cases e : a=d <;> by_cases g : u=v <;> simp [e,g]

theorem joint_basis (n b) : Basis (joint n b) := by
  constructor
  · intro i j
    rw [avg,joint_ortho]
    have pos : (Fintype.card (Word n × Word b) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α:=Word n × Word b))
    split <;> simp [pos]
  · intro x y
    refine Eq.trans ?_ ((joint_ortho n b x y).trans ?_)
    · apply sum_congr rfl
      intro i _
      simp only [joint,chi_comm n i.1,chi_comm b i.2]
    · by_cases e : x=y <;> simp [e]

theorem joint_closed (n b) : Closed (affine (joint n b)) := by
  rintro f g ⟨⟨a,u⟩,d,hf⟩ ⟨⟨c,v⟩,e,hg⟩
  refine ⟨(join n a c,join b u v),d*e,?_⟩
  intro z
  have sig : sign (xor f g z) = sign (f z)*sign (g z) := by
    unfold xor; cases f z <;> cases g z <;> simp [sign]
  rw [sig,hf,hg]
  simp only [joint,chi_join]; ring

def phase : (m : ℕ) → Word m → Word (2*m) → ℝ
  | 0,_,_ => 1
  | m+1,(d,c),(s,t,x) => sign (d && s && t) * phase m c x

def T (m) (f : Word (2*m) → ℝ) (c : Word m) (a : Word (2*m)) :=
  avg fun x => f x * phase m c x * chi (2*m) a x

def bias (m b) (C : Word (2*m) → Word b) (c : Word m)
    (g : Word (2*m) × Word b → Bool) :=
  avg fun x => phase m c x * sign (g (x,C x))

theorem graph_identity (m b) (C : Word (2*m) → Word b) (c : Word m)
    (g : Word (2*m) × Word b → Bool) :
    bias m b C c g =
    ∑ i : Word (2*m) × Word b, hat (joint (2*m) b) g i *
      T m (fun x => chi b i.2 (C x)) c i.1 := by
  unfold bias
  conv_lhs => enter [1,x,2]; rw [←invert (joint_basis (2*m) b) g (x,C x)]
  simp only [avg,T,mul_sum,←mul_div_assoc,sumOfDiv]
  rw [sum_comm]
  apply congrArg (fun u : ℝ => u / (Fintype.card (Word (2*m)) : ℝ))
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  simp only [joint]; ring

#print axioms joint_basis
#print axioms joint_closed
#print axioms graph_identity
end
end Capacity
