import Lean

open Lean

-- Compiled expressions are DAGs. Preserve sharing for large dependent types.
private partial def normalize (e : Expr) : StateM (Std.HashMap ExprStructEq Expr) Expr := do
  if let some cached := (← get)[ExprStructEq.mk e]? then return cached
  let result ← match e with
    | .mdata _ b => normalize b
    | .forallE _ t b i => pure <| .forallE .anonymous (← normalize t) (← normalize b) i
    | .lam _ t b i => pure <| .lam .anonymous (← normalize t) (← normalize b) i
    | .letE _ t v b n => pure <| .letE .anonymous (← normalize t) (← normalize v) (← normalize b) n
    | .app f a => pure <| .app (← normalize f) (← normalize a)
    | .proj n i b => pure <| .proj n i (← normalize b)
    | other => pure other
  modify (·.insert ⟨e⟩ result)
  return result

private def canonical (e : Expr) : Expr := (normalize e).run' {}

private def key (d : ConstantInfo) : Expr :=
  let ps := d.levelParams.toArray
  canonical (d.type.instantiateLevelParamsArray ps (ps.mapIdx fun i _ => Level.param (.num .anonymous i)))

private def declarations (p : String) : IO (Array ConstantInfo) := do
  let path : System.FilePath := p
  let (data, _) ← readModuleData path
  if !data.isModule then return data.constants
  let exported := data.constants.foldl (fun names d => names.insert d.name) ({} : NameSet)
  let parts ← readModuleDataParts #[path, path.addExtension "server", path.addExtension "private"]
  let infos := parts.foldl (fun acc chunk => chunk.1.constants.foldl
    (fun map d => if exported.contains d.name then map.insert d.name d else map) acc)
    ({} : Std.HashMap Name ConstantInfo)
  return infos.toArray.map (·.2)

private def declaration (path name : String) : IO ConstantInfo := do
  let some d := (← declarations path).find? (·.name == name.toName)
    | throw (IO.userError s!"missing {name} in {path}")
  return d

def main (args : List String) : IO Unit := do
  let [mode, input, output] := args | throw (IO.userError "expected scan|check|prove input output")
  if mode == "prove" then initSearchPath (← findSysroot)
  let out ← IO.FS.Handle.mk output .write
  for row in ← IO.FS.lines input do
    match mode, row.splitOn "\t" with
    | "scan", [mod, path] =>
      out.putStrLn s!"M\t{mod}"
      for d in ← declarations path do
        if let .thmInfo _ := d then
          unless d.name.isInternalDetail || isPrivateName d.name do
            let refs := d.type.getUsedConstants.map Name.toString
            out.putStrLn <| String.intercalate "\t" ["T", mod, d.name.toString,
              s!"{d.levelParams.length}/{(key d).hash}", String.intercalate " " refs.toList]
    | "check", [p, a, q, b] =>
      let x ← declaration p a
      let y ← declaration q b
      let equal := x.levelParams.length == y.levelParams.length && (key x).equal (key y)
      out.putStrLn s!"{a}\t{b}\t{equal}"
    | "prove", [targetPath, targetName, providerModule, providerName] =>
      let original ← declaration targetPath targetName
      let env ← importModules #[{ module := providerModule.toName }] {}
      let stmt := Declaration.thmDecl {
        name := `ReasLib.NSAlignment.reuseCheck
        levelParams := original.levelParams
        type := original.type
        value := mkConst providerName.toName (original.levelParams.map Level.param)
      }
      if (env.addDeclCore 50000000 1000 stmt none).isOk then
        out.putStrLn s!"{targetName}\t{providerName}\ttrue"
      else
        throw (IO.userError s!"kernel rejected {providerName} at {targetName}'s type")
    | _, _ => throw (IO.userError s!"invalid input {row}")
