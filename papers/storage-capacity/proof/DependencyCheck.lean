import Coefficient
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  for name in [`Capacity.physical_moment, `Capacity.exact_bank, `C06Limit.compile_one, `C06.finite, `C06.entropy_rate, `C06.capacity_limit, `C06.entropy_coefficient, `C06.rate_coefficient, `Nat.ofDigits_eq_sum_mapIdx] do
    let st := (((CollectAxioms.collect name).run env).run {}).2
    if !(st.visited.contains name) || (env.find? name).isNone then throwError "missing {name}"
    let d := st.visited.contains `Nat.ofDigits_eq_sum_mapIdx
    logInfo m!"{name} visits Nat.ofDigits_eq_sum_mapIdx = {d}"
