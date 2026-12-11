import FiberBridge

noncomputable section
set_option linter.unnecessarySimpa false
open Recovery Recovery.FiberBridge Recovery.CoeffKernel
namespace Recovery.TopologyAdapter

theorem arrayKeys [Inhabited α] (a : Array α) (n : ℕ) (size : a.size=n) :
    (List.range n).map (fun k=>a[k]!)=a.toList := by
  apply List.ext_getElem (by simp [size]); intro k h₁ h₂
  have hk:k<a.size:=by simpa using h₂
  simp [getElem!_pos a k hk]

 
theorem readFiber (n : ℕ) (w : ℕ→List ℕ) (k : ℕ) (f : List (ℕ×ℕ))
    (h : f.all (fun p=>p.1<n && p.2<n && decide (reduced (w p.1) (w p.2)=w k))=true) :
    ∀p∈f,p.1<n ∧ p.2<n ∧ reduced (w p.1) (w p.2)=w k := by
  intro p hp
  have t:=List.all_eq_true.mp h p hp
  simpa [and_assoc] using t

def code (n:ℕ) (p:ℕ×ℕ) := n*p.1+p.2

theorem completeCoverage (n : ℕ) (hn:0<n) (keys : List ℕ) (fib:ℕ→List (ℕ×ℕ))
    (bounds : ∀k∈keys,∀p∈fib k,p.2<n)
    (ord : ((keys.flatMap fib).map (code n)).mergeSort (· ≤ ·) =
      ((allPairs n).map (code n))) : (keys.flatMap fib).Perm (allPairs n) := by
  let D := fun a : ℕ => (a/n,a%n)
  have inv (p : ℕ×ℕ) (hp:p.2<n) : D (code n p)=p := by
    simp [D,code,Nat.mul_add_div hn,Nat.mul_add_mod,Nat.div_eq_of_lt hp,Nat.mod_eq_of_lt hp]
  have L : ((keys.flatMap fib).map (D ∘ code n))=keys.flatMap fib := by
    apply (List.map_congr_left (g:=id) ?_).trans (by simp)
    intro p hp
    obtain ⟨k,hk,hp⟩:=List.mem_flatMap.mp hp
    exact inv p (bounds k hk p hp)
  have R : (allPairs n).map (D ∘ code n)=allPairs n := by
    apply (List.map_congr_left (g:=id) ?_).trans (by simp)
    intro p hp
    obtain ⟨_,_,hm⟩:=List.mem_flatMap.mp hp
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hm
    exact inv _ j.isLt
  have perm := (List.mergeSort_perm ((keys.flatMap fib).map (code n)) (· ≤ ·)).symm
  rw [ord] at perm
  simpa only [List.map_map,L,R] using perm.map D

def inverseIndex : List ℕ := [0,1,2,4,3,5]
def forward (r:Fin 6) (a:ℕ) := (perms[r.val]!)[a]!
def backward (r:Fin 6) (a:ℕ) := (perms[inverseIndex[r.val]!]!)[a]!

theorem inverseDigits (r:Fin 6) (a:Fin 3) : backward r (forward r a.val)=a.val := by
  fin_cases r <;> fin_cases a <;> decide

theorem orbitWords (w : List ℕ) (long : Array (List ℕ)) (p : List ℕ) (r:Fin 6)
    (h:checkPerm w long p=true) (hw:∀a∈w, a<3) :
    (long[p[r.val]!]!).map (backward r)=w := by
  have q : p.map (fun a=>long[a]!) = perms.map (fun perm=>w.map (fun a=>perm[a]!)) := by
    simpa only [checkPerm,decide_eq_true_eq] using h
  have sz:p.length=6:=by simpa [perms] using congrArg List.length q
  have h₁:r.val<(p.map (fun a=>long[a]!)).length:=by simpa [sz] using r.isLt
  have got := List.getElem_of_eq q h₁
  have wordeq : long[p[r.val]!]! = w.map (forward r) := by
    change long[p[r.val]!]! = w.map (fun a => (perms[r.val]!)[a]!)
    simpa only [List.getElem_map,getElem!_pos p r.val (by omega),forward,getElem!_pos perms r.val (by exact r.isLt)] using got
  rw [wordeq,List.map_map]
  apply (List.map_congr_left (g:=id) ?_).trans (by simp)
  intro a ha
  exact inverseDigits r ⟨a,hw a ha⟩

#print axioms arrayKeys
#print axioms completeCoverage
#print axioms orbitWords
end Recovery.TopologyAdapter
