/-
Original Optlib proof resources, source commit 5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3.
The named certificates retain the complete original types through checked kernel declarations
and refer to the verified mathematical proof versions; no public compression claim.
-/
import «experiment».«optlib-merge».tests.OptlibFinalRecovery
open Lean

-- OPTLIB-0244: Sufficient_Descent1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDConvergence.Sufficient_Descent1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0244
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0245: Sufficient_Descent2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDConvergence.Sufficient_Descent2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0245
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0248: Ψ_subdiff_bound
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDConvergence.Ψ_subdiff_bound
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0248
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0253: psiconv
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDConvergence.psiconv
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0253
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0254: limitset_property_1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDConvergence.limitset_property_1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0254
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0257: limitset_property_4
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDConvergence.limitset_property_4
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0257
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0259: sq_le_mul_le_mean
run_cmd do
  let sourceName : Lean.Name := Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `_private.experiment.«optlib-merge».tests.BCDConvergenceRecovery 0) "OptlibRecovery") "BCDConvergence") "sq_le_mul_le_mean"
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0259
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0260: ENNReal.mul_pos_real
run_cmd do
  let sourceName : Lean.Name := Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `_private.experiment.«optlib-merge».tests.BCDConvergenceRecovery 0) "OptlibRecovery") "BCDConvergence") "ENNReal") "mul_pos_real"
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File2.source_0260
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })
