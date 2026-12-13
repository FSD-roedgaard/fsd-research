import Filtered
import GateElimination
import Mathlib.Data.Fintype.Sum

namespace C07Poly
open C07Elim Finset
open scoped Classical
variable {ι J X Z : Type}

theorem pull_run (p : Z → X) {V W : Wire X → Prop} {U : Wire Z → Prop}
    {t} (r : Run V t W) (h : ∀ f, V f → U (f ∘ p)) :
    ∃ T, Run U t T ∧ ∀ f, W f → T (f ∘ p) := by
  induction r generalizing U with
  | nil => exact ⟨U,.nil U,h⟩
  | @next V W t a b ha hb _ ih =>
    have sub : ∀ f, adjoin V (ba a b) f →
        adjoin U (ba (a ∘ p) (b ∘ p)) (f ∘ p) := by
      rintro f (hf|⟨g,hg,rfl⟩)
      · exact Or.inl (h f hf)
      · exact Or.inr ⟨_,h g hg,rfl⟩
    obtain ⟨T,rt,ans⟩ := ih sub
    exact ⟨T,.next (h a ha) (h b hb) rt,ans⟩

theorem pull_poly (p : Z → X) {V : Wire X → Prop} {U : Wire Z → Prop}
    {d f} (h : ∀ g, V g → U (g ∘ p)) (hf : Poly V d f) :
    Poly U d (f ∘ p) := by
  induction hf with
  | const d b => exact .const d b
  | add _ _ i j => exact .add i j
  | up _ i => exact .up i
  | times a _ i => exact .times (h _ a) i

def merge (p : Wire ι × Wire J) : Wire (ι ⊕ J) := Sum.elim p.1 p.2
def partL (x : Wire (ι ⊕ J)) : Wire ι := fun i => x (.inl i)
def partR (x : Wire (ι ⊕ J)) : Wire J := fun j => x (.inr j)
theorem merged (f : Wire (Wire (ι ⊕ J))) (hf : Aff (ι ⊕ J) f) :
    Lift (Aff ι) (f ∘ merge) := by
  induction hf with
  | const b =>
    exact ⟨_,zero,.const b,⟨rfl,fun _ _ => rfl⟩,fun _ _ => (Bool.xor_false b).symm⟩
  | var i =>
    cases i with
    | inl i =>
      exact ⟨_,zero,.var i,⟨rfl,fun _ _ => rfl⟩,fun x _ => (Bool.xor_false (x i)).symm⟩
    | inr j =>
      exact ⟨_,fun y => y j,.const false,⟨rfl,fun _ _ => rfl⟩,fun _ y =>
        (Bool.false_xor (y j)).symm⟩
  | add _ _ i j =>
    obtain ⟨a,b,ha,hb,e⟩ := i
    obtain ⟨u,v,hu,hv,t⟩ := j
    refine ⟨_,bx b v,.add ha hu,⟨?_,?_⟩,?_⟩
    · simp [bx,hb.nil,hv.nil]
    · intro s t; simp only [bx,hb.xor,hv.xor]; exact exchange ..
    · intro x y; change ((_ ∘ merge) (x,y) ^^ (_ ∘ merge) (x,y)) = _
      rw [e,t]; exact exchange ..

def Essential [Fintype J] (P : Wire ι → Wire J) :=
  ∀ s t : Wire J, Aff ι (fun x => dot (P x) s ^^ dot (P x) t) → s=t

noncomputable def core [Fintype J] (P : Wire ι → Wire J) : Wire (Wire (ι ⊕ J)) :=
  fun x => dot (P (partL x)) (partR x)

theorem residual [Fintype ι] {h : Wire (Wire ι)} {T k}
    (r : Run (Lift (Aff ι)) k T) (out : T (ip h)) :
    ∃ t W, t+Fintype.card ι=k ∧ Run (Aff ι) t W ∧ Poly W 2 h := by
  obtain ⟨t,W,H,e,run,coords,ans⟩ := eliminate_ip base_closed r out
  refine ⟨t,W,e,run,?_⟩
  have aux (l : List ι) : Poly W 2 (fun x =>
      l.foldr (fun i a => ((x i && H x i) ^^ a)) false) := by
    induction l with
    | nil => exact .const 2 false
    | cons i l ih => exact .add (.times (preserve run (.var i)) (atom (coords i))) ih
  have q := Poly.add (Poly.up (atom ans)) (aux univ.toList)
  have u : bx (fun x => h x ^^ dot x (H x)) (fun x => dot x (H x)) = h := by
    funext x; simp [bx,Bool.xor_assoc]
  rw [←u]; exact q

theorem new_degree [Fintype ι] {h : Wire (Wire ι)} {T k}
    (r : Run (Lift (Aff ι)) k T) (out : T (ip h)) :
    ∃ t, t+Fintype.card ι=k ∧ Poly (Aff ι) (2+t) h := by
  obtain ⟨t,W,e,run,q⟩ := residual r out
  exact ⟨t,e,reverse_run run q⟩

theorem reduced [Fintype ι] [Fintype J] {P : Wire ι → Wire J} {T k}
    (r : Run (Lift (Aff (ι ⊕ J))) k T) (out : T (ip (core P))) :
    ∃ t W, t+Fintype.card (ι ⊕ J)=k ∧ Run (Lift (Aff ι)) t W ∧
      Poly W 2 (fun x : Wire ι × Wire J => dot (P x.1) x.2) := by
  obtain ⟨t,W,e,run,q⟩ := residual r out
  obtain ⟨U,rr,sub⟩ := pull_run merge run merged
  exact ⟨t,U,e,rr,pull_poly merge sub q⟩

#print axioms new_degree
#print axioms reduced
end C07Poly
