/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.ZetaLogarithm
import ReasLib.NumberTheory.LSeries.ZetaZeroFreeRegion
import ReasLib.NumberTheory.LSeries.ZeroResolvent
import ReasLib.NumberTheory.LSeries.Lindelof
import ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.Poincare
import ReasLib.NumberTheory.LSeries.RiemannHypothesis

/-!
Trace types and proof bodies in each root's own import closure. Lean may
generate the same auxiliary name in several modules. Only an unambiguous
declaration in the same owner module counts toward the intersection.
Trace the zero-free region, reciprocal, heat, resolvent and geometric criteria separately.
Their dependencies are excluded from the intersection for the two main theorems.
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let hdr := env.header
  let trace (root source : Name) : Lean.Elab.Command.CommandElabM (Std.HashSet (Name × Name)) := do
    let mut modules := ({} : NameSet).insert source
    for m in hdr.moduleNames.reverse, data in hdr.moduleData.reverse do
      if !modules.contains m then continue
      for i in data.imports do
        if i.module.getRoot == `ReasLib then modules := modules.insert i.module
    let mut owners : Std.HashMap Name (Name × ConstantInfo) := {}
    let mut ambiguous : Std.HashSet Name := {}
    for m in hdr.moduleNames, data in hdr.moduleData do
      if !modules.contains m then continue
      for ci in data.constants do
        if owners.contains ci.name then
          ambiguous := ambiguous.insert ci.name
        else
          owners := owners.insert ci.name (m, ci)
    let mut todo := [root]
    let mut seen : Std.HashSet Name := {}
    let mut reached : Std.HashSet (Name × Name) := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if seen.contains name then continue
      seen := seen.insert name
      let some (m, ci) := owners[name]? | throwError "Missing {name} in the imports of {root}"
      unless ambiguous.contains name do reached := reached.insert (m, name)
      for d in ci.getUsedConstantsAsSet do
        if owners.contains d then todo := d :: todo
    IO.println s!"{root} reaches {seen.size} names, {reached.size} with one owner"
    return reached
  let rh ← trace `riemannHypothesis `ReasLib.NumberTheory.LSeries.RiemannHypothesis
  let poincare ← trace `DifferentialGeometry.Topology.poincare_conjecture
    `ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.Poincare
  let common := rh.filter (fun c => poincare.contains c)
  let writeShared (suffix : String) (items : Std.HashSet (Name × Name)) :
      Lean.Elab.Command.CommandElabM Unit := do
    if let some path ← IO.getEnv "REASLIB_SHARED_TSV" then
      let mut rows := #[]
      for (m, n) in items do
        rows := rows.push s!"{m}\t{n}"
      IO.FS.writeFile (path ++ suffix) (String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n")
  let check (root source : Name) (suffix : String) (required : List (Name × Name)) :
      Lean.Elab.Command.CommandElabM Unit := do
    let reached ← trace root source
    let shared := reached.filter (fun c => poincare.contains c)
    for (m, n) in required do
      unless shared.contains (m, n) do
        throwError "Poincaré and {root} must use {n} from {m}"
    IO.println s!"Poincaré and {root} share {shared.size} declarations"
    writeShared suffix shared
  check `riemannZeta.exists_classicalZeroFree `ReasLib.NumberTheory.LSeries.ZetaZeroFreeRegion
    ".region" [
      (`ReasLib.Analysis.Complex.Disc.Reflection, `Complex.Disc.norm_reflected_on_sphere),
      (`ReasLib.Analysis.Complex.Disc.Automorphism, `Complex.hasDerivAt_diskMoebius),
      (`ReasLib.Analysis.InnerProductSpace.LogNorm, `hasStrictFDerivAt_log_norm),
      (`ReasLib.Analysis.Complex.Gradient, `Complex.gradient_log_norm_eq_conj_logDeriv),
      (`ReasLib.Analysis.Complex.Disc.Derivative, `Complex.Disc.exists_disc_chart),
      (`ReasLib.Analysis.Complex.Disc.Derivative, `Complex.Disc.norm_deriv_mul_sq_le_of_re_le),
      (`ReasLib.Analysis.Complex.Disc.Derivative, `InnerProductSpace.HarmonicOnNhd.norm_gradient_le_of_le),
      (`ReasLib.Analysis.Complex.Disc.Derivative, `Complex.Disc.norm_logDeriv_le)]
  check `riemannHypothesis_iff_norm_inv_bound `ReasLib.NumberTheory.LSeries.Lindelof
    ".reciprocal" [
      (`ReasLib.Topology.Connected.Punctured, `IsOpen.isPathConnected_sdiff_singleton_of_chart),
      (`ReasLib.Topology.Connected.Punctured, `IsOpen.isPreconnected_sdiff_singleton_of_punctured_nhds),
      (`ReasLib.Topology.Connected.Punctured, `Metric.isPathConnected_ball_sdiff_singleton),
      (`ReasLib.Analysis.ODE.Gronwall.Interval, `norm_le_gronwallBound_of_hasDerivAt),
      (`ReasLib.Analysis.Complex.Disc.Reflection, `Complex.Disc.reflected_ne_zero),
      (`ReasLib.Analysis.Complex.Disc.Derivative, `Complex.Disc.norm_logDeriv_le)]
  check `riemannHypothesis_iff_heatTrace `ReasLib.NumberTheory.LSeries.ZeroHeatTrace
    ".heat" [
      (`ReasLib.Analysis.SpecialFunctions.Gaussian.HeatKernel, `Gaussian.heatKernel),
      (`ReasLib.Analysis.SpecialFunctions.Gaussian.HeatKernel, `Gaussian.baseHeatMass),
      (`ReasLib.Analysis.InnerProductSpace.HilbertBasis, `HilbertBasis.hasSum_inner_sq),
      (`ReasLib.Topology.Connected.Punctured, `Metric.isPathConnected_ball_sdiff_singleton)]
  check `riemannHypothesis_iff_heatIntegral_samples `ReasLib.NumberTheory.LSeries.ZeroResolvent
    ".resolvent" [
      (`ReasLib.Analysis.SpecialFunctions.Gaussian.HeatKernel, `Gaussian.heatKernel),
      (`ReasLib.Analysis.SpecialFunctions.Gaussian.HeatKernel, `Gaussian.baseHeatMass),
      (`ReasLib.Topology.Connected.Punctured, `Metric.isPathConnected_ball_sdiff_singleton)]
  check `riemannHypothesis_iff_regularizedPrimitive_locally_injective
    `ReasLib.NumberTheory.LSeries.ZetaLogarithm ".localDegree" [
      (`ReasLib.Analysis.Complex.LocalDegree, `Complex.exists_power_chart_of_deriv_order),
      (`ReasLib.Analysis.Complex.LocalDegree, `Complex.deriv_ne_zero_of_analyticAt_of_injOn),
      (`ReasLib.Analysis.Complex.LogLift.Analytic, `AnalyticAt.exists_root)]
  check `riemannHypothesis_iff_regularized_roots `ReasLib.NumberTheory.LSeries.ZetaLogarithm
    ".roots" [
      (`ReasLib.Analysis.Complex.LogLift, `Complex.existsUnique_continuous_log_lift),
      (`ReasLib.Analysis.Complex.LogLift.Analytic, `AnalyticAt.log_lift),
      (`ReasLib.Analysis.Complex.LogLift.Analytic, `AnalyticOnNhd.exists_log),
      (`ReasLib.Analysis.Complex.LogLift.Analytic, `AnalyticOnNhd.exists_root)]
  let mut names : Std.HashSet Name := {}
  let mut sources : NameSet := {}
  let mut publicCount := 0
  for (m, n) in common do
    sources := sources.insert m
    names := names.insert n
    if !n.isInternal then publicCount := publicCount + 1
  let required := [`Matrix.frobenius_norm_sq_eq_sum, `Matrix.trace_star_mul_self_eq_norm_sq,
    `Matrix.frobenius_norm_mul_of_conjTranspose_mul_self, `DenseRange.eq,
    `Matrix.fderiv_det_apply_eq_trace, `Matrix.IsHermitian.trace_eq_sum_eigenvalues₀,
    `Matrix.PosSemidef.norm_det_le_of_sub_posSemidef, `Matrix.adjugate_eq_det_smul_of_mul_eq_one,
    `LinearMap.IsSymmetric.eigenvalues_le_of_re_inner_le_on_submodule,
    `HasDerivAt.map_clm, `DifferentiableOn.norm_deriv_le_of_sphere,
    `ContinuousLinearMap.strongIntegral_apply, `MeasureTheory.sq_lintegral_le_mul,
    `MeasureTheory.lintegral_image_le_lintegral_abs_det_fderiv_mul,
    `MeasureTheory.MeasurePreserving.fubini, `MeasureTheory.integral_rpow_neg_le_of_sublevel,
    `MeasureTheory.Measure.encard_mul_ball_le_of_separated, `IsEvenlyCovered.exists_tendsto_lift,
    `MeasureTheory.IsGaussianVolume.realSq, `MeasureTheory.IsGaussianVolume.integral_exp_eq,
    `ContinuousOn.integrable_slice_of_compact_support, `IsCompact.exists_contMDiff_extensions,
    `Matrix.star_dotProduct_gram_mulVec_self, `InnerProductSpace.gramSchmidt_inner_eq_norm_sq,
    -- Boundary regularity and BesselSystem.open_cell both use this operator norm estimate.
    `ContinuousLinearMap.opNorm_sq_le_hilbertSchmidtInner,
    `ContinuousLinearMap.hilbertSchmidtInner_self_eq_sum_norm_sq,
    `Orthonormal.sum_norm_sq_map_le, `Finset.norm_sum_sq_le_sum_mul_sum_div,
    `Sobolev.enorm_sq_le_lintegral_energy, `Matrix.analyticAt_inv_of_det_ne_zero]
  for n in required do
    unless names.contains n do throwError "Both results must use {n}"
  IO.println s!"Shared dependencies {common.size} from {sources.size} modules, {publicCount} non-internal"
  IO.println s!"Verified {required.length} named witnesses"
  writeShared "" common
