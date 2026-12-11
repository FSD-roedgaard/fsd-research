import QuadraticScalar
namespace Recovery.FiniteData
open Recovery.Quadratic
def dot : List Int → List Int → Int
  | a::x,b::y => a*b+dot x y
  | _,_ => 0
def rentry (d D m : Nat) (g : Array (Array ZPair)) (l : Array (List Int))
    (i j : Nat) : ZPair :=
  let z := (g[min i j]!)[max i j-min i j]!
  ((m:ℤ)^2*z.1 - D*dot l[i]! l[j]!, (m:ℤ)^2*z.2)
def mag (d : Nat) (x : ZPair) : ZPair := if nonnegative d x then x else neg x
def margin (d D m : Nat) (g : Array (Array ZPair)) (l : Array (List Int)) (i : Nat) : ZPair :=
  ((List.range g.size).foldl (fun v j => if j==i then v else
    plus v (neg (mag d (rentry d D m g l i j))))) (rentry d D m g l i i)
def checked (d D m : Nat) (g : Array (Array ZPair)) (l : Array (List Int)) (i : Nat) : Bool :=
  nonnegative d (margin d D m g l i)
theorem value_mag (d : Nat) (x : ZPair) : value d (mag d x) = |value d x| := by
  unfold mag
  split <;> rename_i h
  · exact (abs_of_nonneg ((nonnegative_iff _ _).mp h)).symm
  · rw [value_neg,abs_of_nonpos]
    exact le_of_lt (lt_of_not_ge (fun hp => h ((nonnegative_iff _ _).mpr hp)))
#print axioms value_mag
end Recovery.FiniteData
