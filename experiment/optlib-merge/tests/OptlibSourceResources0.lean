/-
Original Optlib proof resources, source commit 5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3.
The named certificates retain the complete original types through checked kernel declarations
and refer to the verified mathematical proof versions; no public compression claim.
-/
import «experiment».«optlib-merge».tests.OptlibFinalRecovery
open Lean

-- OPTLIB-0056: ADMM_iter_process₂'_eq2_1'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₂'_eq2_1'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0056
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0057: ADMM_iter_process₂'_eq2_1'_1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₂'_eq2_1'_1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0057
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0059: ADMM_iter_process₂'_eq2_2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₂'_eq2_2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0059
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0060: ADMM_iter_process₂'_eq2_3
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ADMM_iter_process₂'_eq2_3
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0060
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0066: Φ_isdescending_eq1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_eq1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0066
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0067: Φ_isdescending_eq2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_eq2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0067
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0068: Φ_isdescending_eq3
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_eq3
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0068
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0069: Φ_isdescending_eq3'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_eq3'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0069
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0072: expended_u_gt_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.expended_u_gt_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0072
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0073: expended_v_gt_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.expended_v_gt_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0073
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0074: starRingEnd_eq_R
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.starRingEnd_eq_R
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0074
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0075: expended_u_v_gt_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.expended_u_v_gt_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0075
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0076: substitution1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.substitution1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0076
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0077: substitution2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.substitution2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0077
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0078: Φ_isdescending_inequ1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_inequ1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0078
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0079: A'υ_inthesubgradient
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A'υ_inthesubgradient
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0079
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0080: Φ_isdescending_inequ2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_inequ2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0080
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0081: Φ_isdescending_inequ3
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_inequ3
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0081
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0082: Φ_isdescending_inequ4
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_inequ4
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0082
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0084: Φ_isdescending_eq2'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_eq2'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0084
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0085: Φ_isdescending_inequ5'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_inequ5'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0085
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0088: M_le
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.M_le
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0088
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0089: Φ_isdescending_inequ6
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_inequ6
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0089
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0091: Φ_isdescending_inequ7
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isdescending_inequ7
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0091
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0092: τ_segment
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.τ_segment
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0092
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0093: τ_min1_1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.τ_min1_1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0093
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0094: τ_min1_2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.τ_min1_2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0094
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0095: τ_min2_1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.τ_min2_1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0095
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0096: τ_min2_2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.τ_min2_2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0096
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0097: τ_min3_1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.τ_min3_1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0097
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0098: τ_min3_2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.τ_min3_2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File0.source_0098
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })
