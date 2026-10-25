/-
Original Optlib proof resources, source commit 5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3.
The named certificates retain the complete original types through checked kernel declarations
and refer to the verified mathematical proof versions; no public compression claim.
-/
import «experiment».«optlib-merge».tests.OptlibFinalRecovery
open Lean

-- OPTLIB-0284: BCD.cpos
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDScheme.BCD.cpos
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File3.source_0284
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0285: BCD.dpos
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDScheme.BCD.dpos
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File3.source_0285
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0286: sub_prod
run_cmd do
  let sourceName : Lean.Name := Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `_private.experiment.«optlib-merge».tests.BCDSchemeRecovery 0) "OptlibRecovery") "BCDScheme") "sub_prod"
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File3.source_0286
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0291: BCD.lip₁
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.BCDScheme.BCD.lip₁
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File3.source_0291
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })
