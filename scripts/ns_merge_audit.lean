import Lean

open Lean Meta

private def normalizeUniverses (d : ConstantInfo) (e : Expr) : Expr :=
  let ps := d.levelParams.toArray
  e.instantiateLevelParamsArray ps (ps.mapIdx fun i _ => Level.param (.num .anonymous i))

private def same (env : Environment) (a b : Expr) : IO Bool :=
  ({ env, opts := maxHeartbeats.set {} 400000 } : PPContext).runMetaM do
    withTransparency .all (isDefEq a b)

-- Each row names an original artifact, a legacy import exercised by the consumer,
-- and the declarations whose implementation was factored into a curated module.
def main (args : List String) : IO Unit := do
  let [spec] := args | throw (IO.userError "expected audit TSV")
  initSearchPath (← findSysroot)
  for row in ← IO.FS.lines spec do
    let path :: mod :: names := row.splitOn "\t" | throw (IO.userError "invalid audit row")
    let env ← importModules #[{ module := mod.toName }] {}
    let (original, _) ← readModuleData path
    let mut definitions := 0
    for name in names do
      let some before := original.constants.find? (·.name == name.toName)
        | throw (IO.userError s!"missing original declaration {name}")
      let some after := env.find? name.toName
        | throw (IO.userError s!"missing compatibility declaration {name}")
      unless before.levelParams.length == after.levelParams.length &&
          (← same env (normalizeUniverses before before.type) (normalizeUniverses after after.type)) do
        throw (IO.userError s!"type differs for {name}")
      match before, after with
      | .defnInfo a, .defnInfo b =>
        unless ← same env (normalizeUniverses before a.value) (normalizeUniverses after b.value) do
          throw (IO.userError s!"definition differs for {name}")
        definitions := definitions + 1
      | .thmInfo _, .thmInfo _ => pure ()
      | _, _ => throw (IO.userError s!"kind differs for {name}")
    IO.println s!"{mod}: {names.length} original types, {definitions} original definitions verified"
