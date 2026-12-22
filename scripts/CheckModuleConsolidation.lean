/-
Project repository: https://github.com/optpku/ReasLib
The smooth transition example follows https://github.com/qinz1yang/differential-geometry.
-/

import ReasLib

/-! Verify retired import paths and the declarations moved to their consumers. -/

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "Cannot find the check file"
  let rows ← IO.FS.readFile (dir / ".." / "docs" / "ModuleConsolidation.tsv")
  let mut modules : NameSet := {}
  for m in env.header.moduleNames do modules := modules.insert m
  let sourceTable ← IO.FS.readFile (dir / ".." / "docs" / "StacksCore.tsv")
  let mut sources : NameSet := {}
  let mut stackTargets : Std.HashSet (String × String) := {}
  for line in (sourceTable.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [src, dest, tags] := line.splitOn "\t"
      | throwError "Malformed StacksCore source row {line}"
    unless src.toName.getRoot == `StacksCore && !sources.contains src.toName do
      throwError "Invalid or repeated StacksCore source {src}"
    sources := sources.insert src.toName
    for target in dest.splitOn " " ++ (if tags == "-" then [] else tags.splitOn " ") do
      unless modules.contains target.toName do throwError "Missing {target} for {src}"
      stackTargets := stackTargets.insert (src, target)
  unless sources.size == 445 do throwError "Incomplete StacksCore source index"
  logInfo m!"Verified destinations for {sources.size} StacksCore source files"
  -- A reference can be registered in a different file from the declaration it describes.
  let tagTable ← IO.FS.readFile (dir / ".." / "docs" / "StacksTags.tsv")
  let mut registered : Std.HashSet (String × String × String) := {}
  for m in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    for ref in PersistentEnvExtension.getModuleEntries Mathlib.CrossRef.tagExt env i do
      if ref.database == .stacks then
        registered := registered.insert (ref.tag, m.toString, ref.declName.toString)
  let mut checked : Std.HashSet String := {}
  let mut tagNames : Std.HashSet String := {}
  for row in (tagTable.splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let [tag, src, old, registrar, name, owner, line] := row.splitOn "\t"
      | throwError "Malformed Stacks tag row {row}"
    unless stackTargets.contains (src, registrar) && !old.isEmpty && !checked.contains row do
      throwError "Invalid or repeated StacksCore mapping {row}"
    unless registered.contains (tag, registrar, name) do
      throwError "Missing Stacks tag {tag} for {name} in {registrar}"
    let some idx := env.getModuleIdxFor? name.toName | throwError "Missing {name}"
    unless env.header.moduleNames[idx]! == owner.toName do
      throwError "Expected {name} in {owner}"
    let some span ← findDeclarationRanges? name.toName | throwError "Missing location for {name}"
    unless toString span.selectionRange.pos.line == line do
      throwError "Update the Stacks tag {tag} location for {name} in {owner}"
    checked := checked.insert row
    tagNames := tagNames.insert tag
  unless checked.size == 1157 && tagNames.size == 508 do throwError "Incomplete Stacks tag index"
  logInfo m!"Verified {checked.size} source mappings for {tagNames.size} Stacks tags"
  -- The module index covers imports. A declaration can move independently of its module.
  let text ← IO.FS.readFile (dir / ".." / "docs" / "CanonicalDeclarations.tsv")
  let text := text.crlfToLf
  unless hash text == 2550625549212039108 do
    throwError "Unexpected change to the public declaration table"
  let mut ownerIndex : Std.HashMap String Nat := {}
  for m in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    ownerIndex := ownerIndex.insert m.toString i
  let mut previous : Std.HashSet (String × String) := {}
  let mut current : Std.HashSet (String × String) := {}
  let mut replacements := 0
  for line in (text.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [x, m, y, n, change, _, signature, args] := line.splitOn "\t"
      | throwError "Malformed public declaration row {line}"
    if previous.contains (m, x) || x.isEmpty || args.isEmpty then
      throwError "Repeated or incomplete declaration change for {x} in {m}"
    if x == y then
      unless change == "move" && m != n do throwError "Invalid relocation of {x}"
    else
      unless ["reuse", "specialize"].contains change && !env.contains x.toName do
        throwError "Invalid replacement of {x} in {m}"
      replacements := replacements + 1
    let some i := ownerIndex[n]? | throwError "Missing destination module {n}"
    let some c := env.header.moduleData[i]!.constants.find? (fun c => c.name.toString == y)
      | throwError "Missing declaration {y} in {n}"
    if isPrivateName c.name || c.name.isInternal || c.name.hasMacroScopes then
      throwError "Inaccessible declaration {y} in {n}"
    unless toString (hash (c.levelParams.length, c.type)) == signature do
      throwError "Changed destination type for {y} in {n}"
    previous := previous.insert (m, x)
    current := current.insert (n, y)
  for (n, y) in current do
    if previous.contains (n, y) then throwError "Unresolved intermediate destination {y} in {n}"
  unless previous.size == 5415 && replacements == 4988 do
    throwError "Incomplete declaration migration"
  logInfo m!"Verified {previous.size} public declaration changes at {current.size} destinations"
  let changes ← IO.FS.readFile (dir / ".." / "docs" / "ImportMoves.tsv")
  let mut expanded : NameMap (List String) := {}
  let mut privateHelpers := 0
  let mut consolidated := 0
  let mut approved := ""
  let mut annotated := 0
  let mut commentTags : Std.HashSet String := {}
  for line in (changes.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [old, kind, exports, privateDeps, credits, notes] := line.splitOn "\t"
      | throwError "Malformed import mapping {line}"
    if expanded.contains old.toName || modules.contains old.toName then
      throwError "Active or repeated import mapping {old}"
    unless old.toName.getRoot == `ReasLib && old.toName.toString == old && !credits.isEmpty do
      throwError "Invalid import mapping {old}"
    if kind == "private" then
      let base := "ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars"
      unless [base ++ ".Composition", base ++ ".Congr"].contains old &&
          exports == base && privateDeps.isEmpty && notes == "-" do
        throwError "Unexpected replacement for a private helper in {old}"
      privateHelpers := privateHelpers + 1
    else if kind == "consolidated" then
      unless !exports.isEmpty do
        throwError "Incomplete import replacement for {old}"
      consolidated := consolidated + 1
      approved := approved ++ line ++ "\n"
    else unless ["imports", "namespace", "setup"].contains kind do
      throwError "Unknown import mapping kind for {old}"
    if notes != "-" then
      annotated := annotated + 1
      for tag in notes.splitOn " " do
        unless tag.length == 4 && tag.toList.all (fun c => c.isDigit || c.isUpper) do
          throwError "Malformed Stacks reference {tag} in the comments for {old}"
        commentTags := commentTags.insert tag
    let targets := exports.splitOn " " ++ (if privateDeps.isEmpty then [] else privateDeps.splitOn " ")
    unless targets == targets.eraseDups do throwError "Repeated replacement for {old}"
    for dep in targets do
      unless modules.contains dep.toName do throwError "Missing replacement {dep} for {old}"
    expanded := expanded.insert old.toName targets
  unless consolidated == 85 && hash approved == 10056558201186479494 do
    throwError "Changed import paths for consolidated declarations"
  unless expanded.size == 16978 && privateHelpers == 2 do
    throwError "Incomplete import migration"
  unless annotated == 1351 && commentTags.size == 1205 do
    throwError "Incomplete Stacks references from module comments"
  let paths435 ← IO.FS.readFile (dir / ".." / "docs" / "ConsolidationRoutes.tsv")
  let mut routes : NameMap (String × List String) := {}
  for line in (paths435.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [old, dest, targets] := line.splitOn "\t" | throwError "Malformed projection {line}"
    if routes.contains old.toName then throwError "Repeated projection {old}"
    routes := routes.insert old.toName (dest, targets.splitOn " ")
  let mut projected := 0
  let mut retired : NameSet := {}
  let mut moved : NameMap Name := {}
  for line in (rows.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [old, dest, kind, names] := line.splitOn "\t" | throwError "Invalid row {line}"
    if modules.contains old.toName || retired.contains old.toName || expanded.contains old.toName then
      throwError "Active or repeated path {old}"
    retired := retired.insert old.toName
    if let some (former, targets) := routes.find? old.toName then
      unless former == dest && names == "-" && !modules.contains dest.toName &&
          expanded.find? dest.toName == some targets do
        throwError "Invalid retired destination for {old}"
      for dep in targets do
        unless modules.contains dep.toName do throwError "Missing {dep} for {old} via {dest}"
      projected := projected + 1
    else
      unless modules.contains dest.toName do throwError "Missing destination {dest}"
    if names == "-" then
      unless kind == "index" || kind == "shell" do throwError "Unexpected kind for {old}"
      continue
    unless kind == "content" do throwError "Expected content for {old}"
    for x in names.splitOn " " do
      if moved.contains x.toName then throwError "Repeated declaration {x}"
      moved := moved.insert x.toName old.toName
      let some i := env.getModuleIdxFor? x.toName | throwError "Missing {x}"
      unless env.header.moduleNames[i.toNat]! == dest.toName do
        throwError "Expected {x} in {dest}"
  unless projected == 487 && routes.size == projected do throwError "Invalid projection count"
  unless retired.size == 508 && moved.size == 22 do throwError "Incomplete migration ledger"
  -- This inventory records absence only. It does not assert a one-to-one move.
  let paths ← IO.FS.readFile (dir / ".." / "docs" / "Retired435.txt")
  let mut extra : NameSet := {}
  for path in paths.splitOn "\n" do
    if path.isEmpty then continue
    let name := path.toName
    unless name.getRoot == `ReasLib && name.toString == path do
      throwError "Invalid retired module {path}"
    if modules.contains name || retired.contains name || extra.contains name || expanded.contains name then
      throwError "Active or repeated retirement {path}"
    extra := extra.insert name
  unless extra.size == 586 do throwError "Incomplete 4.35 retirement list"
  let history ← IO.FS.readFile (dir / ".." / "docs" / "DeclarationOrigins.tsv")
  let mut publicResults : Nat := 0
  let mut direct : NameSet := {}
  let mut earlier := 0
  let mut helperRows := 0
  for line in (history.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [old, _, _, _, original, visibility, dest, _, result, relation] := line.splitOn "\t"
      | throwError "Malformed declaration history {line}"
    if expanded.contains old.toName then
      if visibility == "private" || visibility == "local" then
        helperRows := helperRows + 1
        continue
      earlier := earlier + 1
    else if retired.contains old.toName then
      unless relation == "moved" && original == result &&
          moved.find? result.toName == some old.toName && !direct.contains result.toName do
        throwError "Inconsistent declaration move {line}"
      direct := direct.insert result.toName
    else
      unless extra.contains old.toName && ["same-type", "corollary"].contains relation do
        throwError "Unexpected declaration history {line}"
      publicResults := publicResults + 1
    unless visibility == "public" do throwError "Unexpected visibility for {result}"
    let some i := env.getModuleIdxFor? result.toName | throwError "Missing {result}"
    unless env.header.moduleNames[i.toNat]! == dest.toName do
      throwError "Expected {result} in {dest}"
  unless publicResults == 187 do throwError "Incomplete subject migration history"
  unless direct.size == moved.size && earlier == 144 && helperRows == 13 do
    throwError "Incomplete declaration history"
  logInfo m!"Verified {retired.size} mapped paths, {extra.size} other retirements and {moved.size} moved declarations"
  logInfo m!"Verified owners for {publicResults} earlier results"
  logInfo m!"Verified destinations for {publicResults + earlier + direct.size} public history entries"

-- Recover the reflected integral from the shared result without adding a second library lemma.
example : (∫ x in (0 : ℝ)..1, Real.smoothTransition (1 - x)) = 1 / 2 := by
  simpa only [sub_self, sub_zero, Real.smoothTransition.integral_zero_one] using
    intervalIntegral.integral_comp_sub_left Real.smoothTransition 1 (a := 0) (b := 1)
