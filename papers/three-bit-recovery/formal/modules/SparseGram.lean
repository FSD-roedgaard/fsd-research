import CoefficientBridge
import RowBridge

noncomputable section
open Matrix Recovery.Quadratic Recovery.CoeffKernel Recovery.Data
open scoped ComplexOrder
namespace Recovery.CoeffKernel

def sparseVal (d:ℕ) (c:Sparse) (j:ℕ):ℝ :=
  (c.map (fun a=>if a.1=j then value d a.2 else 0)).sum

theorem sparse_sum (d n:ℕ) (c:Sparse) (f:ℕ→ℝ) (hc:∀a∈c,a.1<n) :
    (∑j:Fin n, sparseVal d c j.val*f j.val)=
    (c.map (fun a=>value d a.2*f a.1)).sum := by
  induction c with
  | nil => simp [sparseVal]
  | cons a c ih =>
    have ha:a.1<n:=hc _ (List.mem_cons_self ..)
    have hc':∀b∈c,b.1<n:=fun b h=>hc b (List.mem_cons_of_mem _ h)
    let k:Fin n:=⟨a.1,ha⟩
    have h0 (j:Fin n) : sparseVal d (a::c) j.val=
      (if j=k then value d a.2 else 0)+sparseVal d c j.val := by
      simp only [sparseVal,List.map_cons,List.sum_cons]
      by_cases eq:j=k
      · subst j; simp [k]
      · have ne:a.1≠j.val:=fun e=>eq (Fin.ext e.symm);simp [eq,ne]
    simp only [h0,add_mul,Finset.sum_add_distrib,ih hc',List.map_cons,List.sum_cons,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,k]

 
theorem compressedPSD (d nw:ℕ) (g:Rows) (col:Array Sparse) (mid hs:Rows)
    (gp:Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw d g i.val j.val:ℂ)))
    (bounds:∀u:Fin nw,∀a∈col[u.val]!,a.1<g.size)
    (inn:∀u:Fin nw,∀i:Fin g.size,inner d g i.val col[u.val]! = (mid[u.val]!)[i.val]!)
    (out:∀u v:Fin nw,outer d mid[u.val]! col[v.val]! = (hs[u.val]!)[v.val]!) :
    Matrix.PosSemidef (n:=Fin nw) (fun u v=> (value d (hs[u.val]!)[v.val]!:ℂ)) := by
  let B:=fun (u:Fin nw) (j:ℕ) => sparseVal d col[u.val]! j
  let G:Matrix (Fin g.size) (Fin g.size) ℂ:=fun i j=>(raw d g i.val j.val:ℂ)
  let C:Matrix (Fin nw) (Fin g.size) ℂ:=fun u j=>(B u j.val:ℂ)
  have midEq (u:Fin nw) (i:Fin g.size) :
      (∑j:Fin g.size,B u j.val * raw d g j.val i.val)= value d (mid[u.val]!)[i.val]! := by
    rw [←inn,inner_value]
    change (∑j:Fin g.size,sparseVal d col[u.val]! j.val*(fun k=>raw d g k i.val) j.val)=_
    rw [sparse_sum d g.size col[u.val]! (fun k=>raw d g k i.val) (bounds u)]
    apply congrArg List.sum;apply List.map_congr_left
    intro a _
    change value d a.2*raw d g a.1 i.val=value d ((g[min i.val a.1]!)[max i.val a.1-min i.val a.1]!)*value d a.2
    simp [raw,mul_comm,min_comm a.1 i.val,max_comm a.1 i.val]
  have hEq (u v:Fin nw) :
      (∑j:Fin g.size,(∑k:Fin g.size,B u k.val*raw d g k.val j.val)*B v j.val)=
        value d (hs[u.val]!)[v.val]! := by
    simp only [midEq]
    rw [←out,outer_value]
    conv_lhs => arg 2;intro j;rw [mul_comm]
    change (∑j:Fin g.size,sparseVal d col[v.val]! j.val*(fun k=>value d (mid[u.val]!)[k]!) j.val)=_
    rw [sparse_sum d g.size col[v.val]! (fun k=>value d (mid[u.val]!)[k]!) (bounds v)]
    simp only [mul_comm]
  have pp := gp.mul_mul_conjTranspose_same C
  change (C*G*Cᴴ).PosSemidef at pp
  convert pp using 1
  ext u v
  have fin:=congrArg (fun z:ℝ=>(z:ℂ)) (hEq u v)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,C,G] using fin.symm


 
theorem checkedCompressedPSD (d nw:ℕ) (g:Rows) (col:Array Sparse) (mid hs:Rows)
    (gp:Matrix.PosSemidef (n:=Fin g.size) (fun i j=>(raw d g i.val j.val:ℂ)))
    (size:nw≤col.size)
    (cb:col.all (fun c=>c.all (fun a=>decide (a.1<g.size)))=true)
    (rows:∀u:Fin nw,(((List.range g.size).all (fun i=>decide
      (inner d g i (col[u.val]!)=(mid[u.val]!)[i]!))) &&
      ((List.range nw).all (fun j=>decide (outer d (mid[u.val]!) (col[j]!)=(hs[u.val]!)[j]!))))=true) :
    Matrix.PosSemidef (n:=Fin nw) (fun u v=> (value d (hs[u.val]!)[v.val]!:ℂ)) := by
  apply compressedPSD _ _ _ _ _ _ gp
  · intro u a ha
    have hlt:=lt_of_lt_of_le u.isLt size
    rw [getElem!_pos col u.val hlt] at ha
    exact of_decide_eq_true (List.all_eq_true.mp (Array.all_eq_true.mp cb u.val hlt) _ ha)
  · intro u i
    exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (rows u)).1) i.val
      (List.mem_range.mpr i.isLt))
  · intro u v
    exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (rows u)).2) v.val
      (List.mem_range.mpr v.isLt))

#print axioms checkedCompressedPSD
#print axioms compressedPSD
end Recovery.CoeffKernel
