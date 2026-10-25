/-
Original Optlib proof resources, source commit 5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3.
The named certificates retain the complete original types through checked kernel declarations
and refer to the verified mathematical proof versions; no public compression claim.
-/
import «experiment».«optlib-merge».tests.OptlibFinalRecovery
open Lean

-- OPTLIB-0106: nonneg_prime
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.nonneg_prime
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0106
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0107: nonneg₁
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.nonneg₁
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0107
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0108: nonneg₂
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.nonneg₂
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0108
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0109: Φ₁_nonneg
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ₁_nonneg
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0109
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0110: Φ₂_nonneg
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ₂_nonneg
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0110
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0111: big_is_ge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.big_is_ge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0111
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0112: Φ_is_monotone
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_is_monotone
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0112
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0113: nonneg₃
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.nonneg₃
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0113
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0114: Φ_is_nonneg
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_is_nonneg
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0114
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0115: Φ_bd_above
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_bd_above
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0115
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0116: Φ_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0116
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0117: Φ_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0117
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0118: ey_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0118
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0119: ey_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0119
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0120: unfold_Φ
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.unfold_Φ
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0120
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0121: tau_pos
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.tau_pos
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0121
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0122: rho_pos
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.rho_pos
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0122
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0123: zero_le_tau_mul_rho
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.zero_le_tau_mul_rho
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0123
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0124: max_tau_nonneg
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.max_tau_nonneg
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0124
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0125: max_tau_mul_nonneg
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.max_tau_mul_nonneg
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0125
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0126: ineq1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ineq1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0126
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0127: Φn_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φn_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0127
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0128: A₂e₂_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₂e₂_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0128
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0129: A₂e₂_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₂e₂_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0129
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0130: Φ_sub_nonneg
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_sub_nonneg
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0130
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0131: ineq2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ineq2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0131
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0132: A₁e₁_A₂e₂_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₁e₁_A₂e₂_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0132
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0133: A₁e₁_A₂e₂_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₁e₁_A₂e₂_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0133
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0134: A₁e₁_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₁e₁_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0134
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0135: A₁e₁_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₁e₁_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0135
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0138: x₁_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₁_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0138
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0139: x₁_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₁_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0139
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0140: x₂_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₂_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0140
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0141: x₂_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₂_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0141
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0142: y_isBounded'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.y_isBounded'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0142
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0143: y_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.y_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0143
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0144: times_eq
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.times_eq
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0144
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0145: xy_isBounded
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.xy_isBounded
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0145
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0148: hphi_StrictMono
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.hphi_StrictMono
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0148
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0150: hconverge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.hconverge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0150
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0151: x₁_subseq_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₁_subseq_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0151
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0152: x₂_subseq_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₂_subseq_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0152
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0153: y_subseq_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.y_subseq_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0153
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0155: φ₁_equ
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.φ₁_equ
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0155
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0156: x₁_subseq_converge'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₁_subseq_converge'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0156
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0157: x₂_subseq_converge'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₂_subseq_converge'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0157
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0161: Φ_inequ₁
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_inequ₁
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0161
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0162: Summable₁'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Summable₁'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0162
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0164: Φ_inequ₂
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_inequ₂
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0164
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0165: Summable₂'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Summable₂'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0165
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0167: y_subseq_converge'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.y_subseq_converge'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0167
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0169: converge_zero₁
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.converge_zero₁
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0169
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0170: converge_zero₂
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.converge_zero₂
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0170
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0172: converge_zero₃
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.converge_zero₃
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0172
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0173: Seq_converge_zero₁
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Seq_converge_zero₁
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0173
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0174: Seq_converge_zero₂
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Seq_converge_zero₂
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0174
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0175: Seq_converge_zero₃
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Seq_converge_zero₃
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0175
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0176: sub_Seq_converge_zero₁
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.sub_Seq_converge_zero₁
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0176
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0177: sub_Seq_converge_zero₂
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.sub_Seq_converge_zero₂
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0177
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0178: sub_Seq_converge_zero₃
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.sub_Seq_converge_zero₃
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0178
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0179: sub_Seq_converge_zero₃'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.sub_Seq_converge_zero₃'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0179
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0180: const_smul_subseq₁
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.const_smul_subseq₁
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0180
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0181: const_smul_subseq₂
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.const_smul_subseq₂
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0181
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0182: u_subseq_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.u_subseq_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0182
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0183: v_subseq_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.v_subseq_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0183
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0187: Satisfying_equational_constraint1
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Satisfying_equational_constraint1
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0187
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0189: Satisfying_equational_constraint2
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Satisfying_equational_constraint2
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0189
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0190: Satisfying_equational_constraint'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Satisfying_equational_constraint'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0190
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0191: subconverge_zero₂
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.subconverge_zero₂
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0191
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0192: Satisfying_equational_constraint_norm
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Satisfying_equational_constraint_norm
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0192
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0193: Satisfying_equational_constraint
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Satisfying_equational_constraint
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0193
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0194: Iskktpair
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Iskktpair
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0194
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0207: A₁e₁_A₂e₂_subseq_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₁e₁_A₂e₂_subseq_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0207
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0211: Φ_subseq_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_subseq_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0211
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0212: Φ_ge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_ge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0212
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0213: Φ_bddbelow
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_bddbelow
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0213
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0214: Φ_le
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_le
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0214
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0218: Φ_isMono
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.Φ_isMono
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0218
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0220: A₂e₂_le_Φ
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₂e₂_le_Φ
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0220
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0221: A₂e₂_le_Φ'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₂e₂_le_Φ'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0221
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0222: A₂e₂_pow_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₂e₂_pow_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0222
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0223: A₂e₂_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₂e₂_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0223
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0224: A₁e₁_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₁e₁_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0224
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0225: A₁e₁_converge_zero'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.A₁e₁_converge_zero'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0225
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0226: CA₁e₁_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.CA₁e₁_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0226
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0227: CA₂e₂_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.CA₂e₂_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0227
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0228: e₁_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.e₁_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0228
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0229: e₂_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.e₂_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0229
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0230: ey_le_Φ
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey_le_Φ
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0230
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0231: ey_le_Φ'
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey_le_Φ'
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0231
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0232: const_φ_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.const_φ_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0232
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0233: ey_sqnrm_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey_sqnrm_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0233
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0234: ey_nrm_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey_nrm_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0234
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0235: ey_converge_zero
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.ey_converge_zero
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0235
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0236: x₁_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₁_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0236
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0237: x₂_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.x₂_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0237
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })

-- OPTLIB-0238: y_converge
run_cmd do
  let sourceName : Lean.Name := `OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.y_converge
  let targetName : Lean.Name := `OptlibRecovery.SourceResources.File1.source_0238
  let ci ← Lean.getConstInfo sourceName
  unless ci.isTheorem do throwError "Expected original theorem"
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := targetName, levelParams := ci.levelParams, type := ci.type, value := Lean.mkConst sourceName (ci.levelParams.map Lean.Level.param) })
