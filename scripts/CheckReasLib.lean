/-
Project repository: https://github.com/optpku/ReasLib
The filtration examples use results adapted from https://github.com/AxiomMath/Stacks.
-/

import ReasLib

/-!
Run `lake env lean --tstack=400000 scripts/CheckReasLib.lean` from the repository root.
Compare the source tree, including new files, with the modules imported by the build.
Check that the main results remain available to users of this single import.
-/

-- Restrict this test to modules without constants. A module may still register
-- syntax, tag a declaration or check an example. Stop on an unfamiliar command.
open Lean in
private def onlyLocalSetup (env : Environment) (path : System.FilePath) : IO Bool := do
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (_, initial, messages) ← Parser.parseHeader input
  if messages.hasErrors then return false
  let mut state := initial
  repeat
    let (cmd, next, log) := Parser.parseCommand input { env, options := {} } state {}
    if log.hasErrors || next.recovering || cmd.hasMissing then return false
    if cmd.isOfKind ``Parser.Command.eoi then return input.atEnd next.pos
    if next.pos <= state.pos then return false
    state := next
    if let `(attribute [local instance] $xs:ident*) := cmd then continue
    unless [``Parser.Command.moduleDoc, ``Parser.Command.«namespace», ``Parser.Command.«end»,
        ``Parser.Command.«section», ``Parser.Command.«open», ``Parser.Command.«universe»,
        ``Parser.Command.«variable», ``Parser.Command.«include»,
        ``Parser.Command.«set_option»].contains cmd.getKind do return false

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let dir : System.FilePath := "ReasLib"
  unless (← dir.isDir) && (← (System.FilePath.mk "ReasLib.lean").pathExists) do
    throwError "Run the check from the repository root"
  let mut expected := ({} : NameSet).insert `ReasLib
  for file in ← dir.walkDir do
    if file.extension != some "lean" then continue
    let name := (file.withExtension "").components.foldl Name.str Name.anonymous
    if expected.contains name then throwError "Duplicate module path {file}"
    expected := expected.insert name
  let env ← getEnv
  for name in [`DifferentialGeometry.Topology.poincare_conjecture,
      `DifferentialGeometry.Topology.smooth_poincare_conjecture,
      `riemannHypothesis, `riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re,
      `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive,
      `DeGiorgi.exists_unitBall_W1p_extension,
      `Real.summable_div_nat_mul_log_rpow_of_sum_range_le,
      `Real.integrableOn_one_div_mul_log_rpow, `Real.integral_Ioi_one_div_mul_log_rpow,
      `Asymptotics.IsLittleO.integral_Ioi_log_rpow] do
    unless env.contains name do throwError "Missing public declaration {name}"
  let hdr := env.header
  let mut loaded : NameSet := {}
  let mut count := 0
  for m in hdr.moduleNames, data in hdr.moduleData do
    if m.getRoot != `ReasLib then continue
    if loaded.contains m then throwError "Repeated module {m}"
    unless expected.contains m do throwError "Imported module has no source file: {m}"
    loaded := loaded.insert m
    if m != `ReasLib && m.getPrefix != `ReasLib && data.constants.isEmpty &&
        data.extraConstNames.isEmpty then
      if ← onlyLocalSetup env (modToFilePath "." m "lean") then
        throwError "Empty module {m}. Import its dependencies directly in the modules that use it."
    for c in data.constants do
      count := count + 1
      for ax in ← collectAxioms c.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{m}: {c.name} depends on {ax}"
  for m in expected do
    unless loaded.contains m do throwError "Module missing from ReasLib: {m}"
  IO.println s!"Checked {loaded.size} modules and {count} declaration records"
  IO.println "All dependencies use only propext, Classical.choice and Quot.sound"

-- Both the handle dimension and quadratic field instances are in scope here.
-- Ordinary numerals must still elaborate within the default typeclass budget.
example (d : ℕ) [Fact (d % 4 = 3)] : NeZero d := inferInstance
example (k : ℕ) [NeZero k] : Fact (k = k - 1 + 1) := inferInstance
example : (4 : ℝ) + 4 = 8 := by norm_num
example :
    (∑' ρ : riemannZeta.NontrivialZero, (riemannZeta.order ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) =
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) :=
  riemannZeta.tsum_height

section
open CategoryTheory CategoryTheory.Limits

variable {C I : Type*} [Category* C] [Category* I] {A B : FilteredObject C I}

-- Stacks Project, tag 0121. A filtered map preserves each step.
example (f : A ⟶ B) (i : I) :
    (B.subobject i).Factors (A.filtration.ι.app i ≫ f.hom) :=
  FilteredObject.factors f i

-- Stacks Project, tag 0124. A strict monomorphism induces the source filtration.
example [HasImages C] [HasPullbacks C] (f : A ⟶ B) [Mono f.hom] :
    FilteredObject.IsStrict f ↔ ∀ i : I, A.subobject i = (B.filtration.pullback f.hom).subobject i :=
  FilteredObject.isStrict_iff_subobject_eq_pullback_of_mono f

end

open Matrix SimpleGraph CompleteGraphCut TravelingSalesmanPolytope

example {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℝ} (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : SignType.sign (f x) = SignType.sign (f y) :=
  hs.sign_eq_of_continuousOn hf hn hx hy

example {n : ℕ} (S : Finset (Fin n)) (x : complete_graph_edges n → ℝ) :
    x ∈ subtourFace n S ↔
      x ∈ travelingSalesmanPolytope n ∧ completeGraphCutIncidenceVector S ⬝ᵥ x = 2 := by
  rw [mem_subtourFace_iff, subtourValue_eq_dotProduct]
  have same (a b : Fintype (complete_graph_edges n)) :
      @dotProduct _ ℝ a _ _ (completeGraphCutIncidenceVector S) x =
        @dotProduct _ ℝ b _ _ (completeGraphCutIncidenceVector S) x := by
    rw [Subsingleton.elim a b]
  exact and_congr_right fun _ => iff_of_eq (congrArg (· = (2 : ℝ)) (same _ _))

example {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    (star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun i => (hG.isHermitian.eigenvalues i)⁻¹) :=
  hG.star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary

example {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (x : Fin n → ℝ) :
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    let y : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x
    x ⬝ᵥ x = ∑ i, (y i)^2 ∧
      x ⬝ᵥ (G *ᵥ x) = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 ∧
      x ⬝ᵥ (G⁻¹ *ᵥ x) = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 :=
  hG.quadratic_forms_in_eigenbasis x
