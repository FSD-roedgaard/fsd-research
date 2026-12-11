import CompileUpper
import CubeSupport

namespace C03Rate
open C01 C02Compile

/- Ordinary subset and pair-product projections. The final n blocks in the
   natural-number sum are its n leading raw pairs under C01's Cube recursion. -/
def maskR (m : Nat) : (n : Nat) → Cube (m+n) → Cube n
  | 0, _ => ()
  | n+1,(s,x) => (s,maskR m n x)
def rawL (m : Nat) : (n : Nat) → Cube (pairN (m+n)) → Cube (pairN m)
  | 0,x => x
  | n+1,(_,_,x) => rawL m n x
def rawR (m : Nat) : (n : Nat) → Cube (pairN (m+n)) → Cube (pairN n)
  | 0,_ => ()
  | n+1,(a,b,x) => (a,b,rawR m n x)

theorem query_split (m n : Nat) (w : Cube (m+n)) :
  pairQ (m+n) w =
    bx (pull (rawR m n) (pairQ n (maskR m n w)))
       (pull (rawL m n) (pairQ m (drop m n w))) := by
  induction n with
  | zero => funext x; simp [bx,pull,pairQ,rawL,rawR,drop]
  | succ n ih =>
    obtain ⟨s,w⟩ := w
    funext x; obtain ⟨a,b,x⟩ := x
    change ((s && a && b) ^^ pairQ (m+n) w x) =
      (((s && a && b) ^^ pairQ n (maskR m n w) (rawR m n x)) ^^ pairQ m (drop m n w) (rawL m n x))
    rw [ih w]; exact (Bool.xor_assoc ..).symm

theorem aff_left (m n : Nat) (f : Wire (Cube (pairN m))) (hf : Aff _ f) :
    Aff _ (pull (rawL m n) f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    refine ⟨false,fun x => f (rawL m n x.2),⟨false,_,ih,by intros; simp [pull]⟩,?_⟩
    rintro a ⟨b,x⟩; simp [pull,rawL]

theorem const_aff (n : Nat) (b : Bool) : Aff n (fun _ => b) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨false,_,ih,by intros; simp⟩

theorem aff_right (m n : Nat) (f : Wire (Cube (pairN n))) (hf : Aff _ f) :
    Aff _ (pull (rawR m n) f) := by
  induction n with
  | zero => exact const_aff _ (f ())
  | succ n ih =>
    obtain ⟨a,g,⟨b,h,hh,hg⟩,hf⟩ := hf
    refine ⟨a,fun z => (b && z.1) ^^ h (rawR m n z.2),⟨b,_,ih h hh,by intros; rfl⟩,?_⟩
    rintro s ⟨t,x⟩
    change f (s,t,rawR m n x) = _
    rw [hf,hg]

theorem cache_pull {X Y : Type} {S : Wire X → Prop} {T : Wire Y → Prop} (closed : Closed T)
    (π : Y → X) (hbase : ∀ f, S f → T (pull π f)) (C : List (Wire X))
    (cells : ∀ g ∈ C, T (pull π g)) :
    ∀ f, withCache S C f → T (pull π f) := by
  induction C with
  | nil => exact hbase
  | cons g gs ih =>
    rintro f (hf|⟨v,hv,rfl⟩)
    · exact ih (fun z hz => cells z (.tail _ hz)) _ hf
    · exact closed.xor (ih (fun z hz => cells z (.tail _ hz)) _ hv) (cells _ (.head _))

theorem direct_sum {m n k l b d}
   (hm : feasible m k b) (hn : feasible n l d) : feasible (m+n) (k+l) (b+d) := by
  obtain ⟨C,hC,hc⟩ := hm
  obtain ⟨D,hD,hd⟩ := hn
  let E := C.map (pull (rawL m n)) ++ D.map (pull (rawR m n))
  let S := withCache (Aff _) E
  have cs : Closed S := cacheClosed (affClosed _) E
  refine ⟨E,by simp [E,hC,hD],?_⟩
  intro w
  obtain ⟨i,hi,h1⟩ := hc (drop m n w)
  obtain ⟨j,hj,h2⟩ := hd (maskR m n w)
  have left := canPull h1 (rawL m n) (U:=S) (cache_pull cs _ (fun f h => raw_mem E (aff_left m n f h)) C
    (fun f h => cached_mem (affClosed _) E (List.mem_append_left _ (List.mem_map.mpr ⟨f,h,rfl⟩))))
  have right := canPull h2 (rawR m n) (U:=S) (cache_pull cs _ (fun f h => raw_mem E (aff_right m n f h)) D
    (fun f h => cached_mem (affClosed _) E (List.mem_append_right _ (List.mem_map.mpr ⟨f,h,rfl⟩))))
  exact ⟨j+i,by omega,query_split m n w ▸ canXor cs right left⟩

theorem some_feasible (m k : Nat) : ∃ b, feasible m k b := by
  classical
  let C := storeList (pairQ m)
  refine ⟨C.length,C,rfl,?_⟩
  intro w
  exact ⟨0,Nat.zero_le _,_,.nil _,cached_mem (affClosed _) C (storeList_mem (pairQ m) w)⟩

noncomputable def optimum (m k : Nat) : Nat := by classical exact Nat.find (some_feasible m k)
theorem attains (m k : Nat) : feasible m k (optimum m k) := by classical exact Nat.find_spec _
theorem minimal {m k b} (hf : feasible m k b) : optimum m k ≤ b := by classical exact Nat.find_min' _ hf
theorem monotone_budget {m i j} (hle : i ≤ j) : optimum m j ≤ optimum m i := by
  obtain ⟨C,he,h⟩ := attains m i
  apply minimal
  refine ⟨C,he,?_⟩; intro w; obtain ⟨a,b,c⟩ := h w; exact ⟨a,b.trans hle,c⟩
theorem subadditive (m n k l : Nat) :
    optimum (m+n) (k+l) ≤ optimum m k + optimum n l :=
  minimal (direct_sum (attains m k) (attains n l))

#print axioms direct_sum
#print axioms subadditive
end C03Rate
