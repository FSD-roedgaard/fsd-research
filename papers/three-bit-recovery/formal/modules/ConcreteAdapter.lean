import PhysicalLine

noncomputable section
open Recovery Recovery.CoeffKernel Recovery.FiberBridge Recovery.TopologyAdapter
namespace Recovery.ConcreteAdapter
set_option maxHeartbeats 0

def keys:=List.range 3070
def letter (a:ℕ) : Fin 3 := ⟨a%3,Nat.mod_lt a (by decide)⟩
def back (g:Fin 6) (a:ℕ) : Fin 3 := letter (backward g a)

section
variable (long : Array (List ℕ)) (fib:Array (List (ℕ×ℕ))) (orb:Array (List ℕ))
local notation "W" => (fun k:ℕ=>long[k]!)
local notation "F" => (fun k:ℕ=>fib[k]!)
local notation "P" => (fun k:ℕ=>orb[k]!)

def checkedLabel (k:ℕ) := checkPerm (W k) long (P k) && (F k).all (fun p=>p.1<94 && p.2<94 && decide (reduced (W p.1) (W p.2)=W k))

theorem keysPositive (hf:fib.size=3070) : keys.flatMap F=fib.toList.flatten := by
  have a:=arrayKeys fib 3070 hf
  change (List.range 3070).flatMap (fun k=>fib[k]!)=_
  rw [←a]
  rfl

def fromLiteralTables
    (hn:long.size=3070) (hf:fib.size=3070)
    (alphabet : long.toList.all (fun w=>w.all (fun i=>i<3))=true)
    (nodup : long.toList.Nodup) (base:long[0]! = [] ∧ long[1]! = [0] ∧ long[2]! = [1] ∧ long[3]! = [2])
    (labels:∀k∈keys,checkedLabel long fib orb k=true)
    (packs:((fib.toList.flatMap (fun f=> f.map (fun p=>94*p.1+p.2))).mergeSort (· ≤ ·))=List.range (94*94))
    (canonical:(allPairs 94).map (fun p=>94*p.1+p.2)=List.range (94*94))
    (cols:∀ g:Fin 6,(keys.map (fun k=>(P k)[g.val]!)).mergeSort (· ≤ ·)=keys) : IndexedTopology := by
  have words:(keys.map W)=long.toList:=arrayKeys long _ hn
  have letters (k:ℕ) (hk:k∈keys) : ∀a∈W k,a<3:=by
    have mem:W k∈long.toList:=words ▸ List.mem_map_of_mem hk
    have t:=List.all_eq_true.mp alphabet _ mem
    intro a ha;simpa using (List.all_eq_true.mp t a ha)
  have dig (k:ℕ) (hk:k∈keys):((W k).map letter).map Fin.val=W k:=by
    rw [List.map_map]
    apply (List.map_congr_left (g:=id) ?_).trans (by simp)
    intro a ha;exact Nat.mod_eq_of_lt (letters k hk a ha)
  have checks (k:ℕ) (hk:k∈keys) : checkPerm (W k) long (P k)=true ∧ (F k).all (fun p=>p.1<94 && p.2<94 && decide (reduced (W p.1) (W p.2)=W k))=true := by simpa only [checkedLabel,Bool.and_eq_true] using (labels k hk)
  have grouped (k:ℕ) (hk:k∈keys) := readFiber 94 W k (F k) (checks k hk).2
  let U:=fun k=>(W k).map letter
  have un:(keys.map U).Nodup:=by
    apply List.Nodup.of_map (List.map Fin.val)
    rw [List.map_map]
    change (keys.map (fun k=>((W k).map letter).map Fin.val)).Nodup
    rw [List.map_congr_left (g:=W) dig,words];exact nodup
  have incl (k:Fin 4):U k.val∈keys.map U:=List.mem_map_of_mem (List.mem_range.mpr (by have:=k.isLt;omega))
  have small:U 0=[] ∧ U 1=[0] ∧ U 2=[1] ∧ U 3=[2]:=by
    rcases base with ⟨a,b,c,d⟩
    simp [U,a,b,c,d,letter]
  have complete:(keys.flatMap F).Perm (allPairs 94):=by
    apply completeCoverage 94 (by decide) keys F (fun k hk p hp=>(grouped k hk p hp).2.1)
    rw [keysPositive fib hf]
    change ((fib.toList.flatten.map (fun p=>94*p.1+p.2)).mergeSort (· ≤ ·))=(allPairs 94).map (fun p=>94*p.1+p.2)
    rw [canonical]
    have fl (l:List (List (ℕ×ℕ))) : l.flatten.map (fun p=>94*p.1+p.2)=l.flatMap (fun f=>f.map (fun p=>94*p.1+p.2)) := by induction l <;> simp [*]
    exact (congrArg (fun l=>l.mergeSort (· ≤ ·)) (fl fib.toList)).trans packs
  refine ⟨94,keys,W,letter,back,F,P,?_,dig,un,?_,?_,complete,fun k hk p hp=>(grouped k hk p hp).2.2,?_,?_⟩
  · intro k hk
    have p:= (checks k hk).1
    simp only [checkPerm,decide_eq_true_eq] at p
    simpa [perms] using congrArg List.length p
  · exact small.1 ▸ incl 0
  · intro i;fin_cases i
    · exact small.2.1 ▸ incl 1
    · exact small.2.2.1 ▸ incl 2
    · exact small.2.2.2 ▸ incl 3
  · intro g;have z := (List.mergeSort_perm (keys.map (fun k=>(P k)[g.val]!)) (· ≤ ·)).symm
    rwa [cols] at z
  · intro g k hk
    have eq:=orbitWords (W k) long (P k) g (checks k hk).1 (letters k hk)
    simpa [back,List.map_map,Function.comp_def] using congrArg (List.map letter) eq

end
#print axioms fromLiteralTables
end Recovery.ConcreteAdapter
