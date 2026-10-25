import «experiment».«optlib-merge».tests.BCDSchemeRecovery
import «experiment».«optlib-merge».tests.BCDConvergenceRecovery
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!.toString
    if owner.endsWith "BCDSchemeRecovery" || owner.endsWith "BCDConvergenceRecovery" then
      logInfo m!"BCD_TARGET_NAME {owner} {name.toString} REPR {reprStr name}"
