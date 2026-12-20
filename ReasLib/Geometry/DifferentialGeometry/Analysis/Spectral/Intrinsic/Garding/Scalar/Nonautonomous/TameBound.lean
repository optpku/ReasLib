/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.MetricSlot
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Retag
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricTraceRetag
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphism
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.RoughLaplacian.ConnectionDifference.CovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance scalarTameTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance scalarTameTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance scalarTameTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance scalarTameTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

noncomputable def traceCast
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 2 0 :=
  SmoothCcTensor.retagEquiv h q 2 0
    (pureTrace h h 0)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem trace_retag_eq
    (q h : SmoothRiemannianMetric I M) :
    traceCast (I := I) q h =
      ccOperatorFieldComp (I := I) (M := M) q 2 2 0
        (pureTrace q q 0)
        (slotExtend (I := I) (M := M) q 1 1
          (sharpFlatEndoCc (I := I) q h)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [traceCast, SmoothCcTensor.retag_toSection,
    operatorFieldComposition_toSection, pureTrace_toSection,
    slotExtend_toSection, sharpFlatEndoCc_toSection,
    ContinuousLinearMap.comp_apply]
  exact trace_slot_flat (I := I) q h x D

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceCast_self (q : SmoothRiemannianMetric I M) :
    traceCast (I := I) q q = pureTrace q q 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [traceCast, SmoothCcTensor.retag_toSection]

noncomputable def scalarFluxCoeff
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 1 1 :=
  sharpFlatEndoCc (I := I) q h - sharpFlatEndoCc (I := I) q q

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarFlux_eval (q h : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (scalarFluxCoeff (I := I) q h).toSection x) om) w =
      cotangentToDual (I := I) om
        (metricComparisonDifferenceEndomorphism (I := I) q h x w) := by
  rw [scalarFluxCoeff, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply]
  rw [show cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x from
          (sharpFlatEndoCc (I := I) q h).toSection x om) -
          (show Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) q q).toSection x om)) w =
      cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) q h).toSection x om)) w -
        cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) q q).toSection x om)) w from by
    rw [← cotangentToDualLinear_apply, map_sub, LinearMap.sub_apply,
      cotangentToDualLinear_apply, cotangentToDualLinear_apply]]
  rw [sharpFlatEndo_eval (I := I) (M := M),
    sharpFlatEndo_eval (I := I) (M := M)]
  rw [metricComparisonEndomorphism_eq_diff_add_id (I := I) q h x w]
  have hself : metricComparisonEndomorphism (I := I) q q x w = w := by
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]
  rw [hself, map_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cc_flux_slot (q h : SmoothRiemannianMetric I M)
    (A : SmoothCcTensor q 0 1) :
    operatorFieldApply (I := I) (M := M) q 1 1 (scalarFluxCoeff (I := I) q h) A =
      operatorFieldApply (I := I) (M := M) q 1 1
        (slotInsertEndoCc (I := I) (M := M) q 0
          (metricComparisonDifferenceEndomorphismField (I := I) q h)) A := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 0 1 x
  intro z
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [operatorFieldApplication_toSection, operatorFieldApplication_toSection, slotInsertEndoCc_toSection]
  change cotangentToDual (I := I)
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (scalarFluxCoeff (I := I) q h).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
          A.toSection x) z)) w =
    cotangentToDual (I := I)
      (slotInsertEndomorphism (I := I) (M := M) 1 0 x
        (metricComparisonDifferenceEndomorphism (I := I) q h x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
          A.toSection x) z)) w
  rw [scalarFlux_eval (I := I) (M := M),
    cotangent_slot_apply (I := I) (M := M)]

noncomputable def scalarTraceCoeff
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 2 0 :=
  traceCast (I := I) q h - pureTrace q q 0

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem scalar_trace_factor
    (q h : SmoothRiemannianMetric I M) :
    scalarTraceCoeff (I := I) q h =
      ccOperatorFieldComp (I := I) (M := M) q 2 2 0
        (pureTrace q q 0)
        (slotExtend (I := I) (M := M) q 1 1
          (scalarFluxCoeff (I := I) q h)) := by
  rw [scalarTraceCoeff, scalarFluxCoeff, slotExtend_sub, operatorFieldComposition_sub_right]
  rw [← trace_retag_eq (I := I) (M := M) q h,
    ← trace_retag_eq (I := I) (M := M) q q, traceCast_self]

omit [SigmaCompactSpace M] in
theorem scalar_flux_split
    (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 0) :
    operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
        (iteratedCovGrad (I := I) q 0 0 2 U) =
      covDivergence (I := I) (M := M) q 0
          (operatorFieldApply (I := I) (M := M) q 1 1
            (scalarFluxCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 1 U)) -
        operatorFieldApply (I := I) (M := M) q 1 0
          (ccOperatorFieldComp (I := I) (M := M) q 1 2 0
            (pureTrace q q 0)
            (covGrad (I := I) (M := M) q 1 1
              (scalarFluxCoeff (I := I) q h)))
          (iteratedCovGrad (I := I) q 0 0 1 U) := by
  have htwo :
      covGrad (I := I) (M := M) q 0 1
          (iteratedCovGrad (I := I) q 0 0 1 U) =
        iteratedCovGrad (I := I) q 0 0 2 U := by
    exact (iteratedCovGrad_succ (I := I) q 0 0 1 U).symm
  have hdiv := covDiv_operatorFieldApply (I := I) (M := M) q
    (scalarFluxCoeff (I := I) q h)
    (iteratedCovGrad (I := I) q 0 0 1 U)
  rw [htwo] at hdiv
  rw [scalar_trace_factor, hdiv]
  abel

theorem cc_pair_split
    (q h : SmoothRiemannianMetric I M) (X U : SmoothCcTensor q 0 0) :
    tensorL2Inner (I := I) (M := M) q 0 0
        X.toFun
        (operatorFieldApply (I := I) (M := M) q 2 0
          (scalarTraceCoeff (I := I) q h)
          (iteratedCovGrad (I := I) q 0 0 2 U)).toFun =
      -tensorL2Inner (I := I) (M := M) q 0 1
          (covGrad (I := I) (M := M) q 0 0
            X).toFun
          (operatorFieldApply (I := I) (M := M) q 1 1
            (slotInsertEndoCc (I := I) (M := M) q 0
              (metricComparisonDifferenceEndomorphismField (I := I) q h))
            (iteratedCovGrad (I := I) q 0 0 1 U)).toFun -
        tensorL2Inner (I := I) (M := M) q 0 0
          X.toFun
          (operatorFieldApply (I := I) (M := M) q 1 0
            (ccOperatorFieldComp (I := I) (M := M) q 1 2 0
              (pureTrace q q 0)
              (covGrad (I := I) (M := M) q 1 1
                (scalarFluxCoeff (I := I) q h)))
            (iteratedCovGrad (I := I) q 0 0 1 U)).toFun := by
  let B₀ : SmoothCcTensor q 0 1 :=
    operatorFieldApply (I := I) (M := M) q 1 1
      (scalarFluxCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 1 U)
  let B : SmoothCcTensor q 0 1 :=
    operatorFieldApply (I := I) (M := M) q 1 1
      (slotInsertEndoCc (I := I) (M := M) q 0
        (metricComparisonDifferenceEndomorphismField (I := I) q h))
      (iteratedCovGrad (I := I) q 0 0 1 U)
  let D : SmoothCcTensor q 0 0 :=
    operatorFieldApply (I := I) (M := M) q 1 0
      (ccOperatorFieldComp (I := I) (M := M) q 1 2 0
        (pureTrace q q 0)
        (covGrad (I := I) (M := M) q 1 1
          (scalarFluxCoeff (I := I) q h)))
      (iteratedCovGrad (I := I) q 0 0 1 U)
  have hB : B₀ = B := by
    exact cc_flux_slot (I := I) (M := M) q h
      (iteratedCovGrad (I := I) q 0 0 1 U)
  have hgreen :
      tensorL2Inner (I := I) (M := M) q 0 1
          (covGrad (I := I) (M := M) q 0 0 X).toFun B₀.toFun =
        -tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (covDivergence (I := I) (M := M) q 0 B₀).toFun := by
    exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) q 0 X B₀
  have hsub :
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (covDivergence (I := I) (M := M) q 0 B₀ - D).toFun =
        tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
            (covDivergence (I := I) (M := M) q 0 B₀).toFun -
          tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun := by
    calc
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (covDivergence (I := I) (M := M) q 0 B₀ - D).toFun =
          (⟪X, covDivergence (I := I) (M := M) q 0 B₀ - D⟫_ℝ : ℝ) :=
        (SmoothCcTensor.inner_def (I := I) (M := M) X
          (covDivergence (I := I) (M := M) q 0 B₀ - D)).symm
      _ = (⟪X, covDivergence (I := I) (M := M) q 0 B₀⟫_ℝ : ℝ) -
          (⟪X, D⟫_ℝ : ℝ) := by rw [inner_sub_right]
      _ = tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
            (covDivergence (I := I) (M := M) q 0 B₀).toFun -
          tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun := by
        rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  rw [scalar_flux_split (I := I) (M := M) q h U]
  change tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
      (covDivergence (I := I) (M := M) q 0 B₀ - D).toFun = _
  rw [hsub]
  change tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
        (covDivergence (I := I) (M := M) q 0 B₀).toFun -
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun =
    -tensorL2Inner (I := I) (M := M) q 0 1
        (covGrad (I := I) (M := M) q 0 0 X).toFun B.toFun -
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun
  rw [← hB]
  linarith

noncomputable def connTraceCoeff
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 1 0 :=
  ccOperatorFieldComp (I := I) (M := M) q 1 2 0 (traceCast (I := I) q h)
    (connectionDifferenceSection (I := I) h q)

noncomputable def scalarLapDiffCc
    (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 0) :
    SmoothCcTensor q 0 0 :=
  operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 2 U) -
    operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 1 U)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarLapDiff_add
    (q h : SmoothRiemannianMetric I M) (U V : SmoothCcTensor q 0 0) :
    scalarLapDiffCc (I := I) q h (U + V) =
      scalarLapDiffCc (I := I) q h U + scalarLapDiffCc (I := I) q h V := by
  simp only [scalarLapDiffCc, iteratedCovGrad_add, operatorFieldApplication_add_right]
  abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarLapDiff_smul
    (q h : SmoothRiemannianMetric I M) (c : ℝ) (U : SmoothCcTensor q 0 0) :
    scalarLapDiffCc (I := I) q h (c • U) = c • scalarLapDiffCc (I := I) q h U := by
  simp only [scalarLapDiffCc, iteratedCovGrad_smul, operatorFieldApplication_smul_right]
  module

/-- The first-order coefficient after putting the scalar Laplacian difference
in divergence form. -/
def scalarLapDiffDrift (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 1 0 :=
  ccOperatorFieldComp q 1 2 0 (pureTrace q q 0)
    (covGrad q 1 1 (scalarFluxCoeff q h)) + connTraceCoeff q h

theorem scalarLapDiffCc_divergence (q h : SmoothRiemannianMetric I M) :
    HasMetricDivergenceForm q h 0 (scalarLapDiffCc q h) (scalarLapDiffDrift q h) := by
  intro X U
  rw [scalarLapDiffDrift, scalarLapDiffCc, ← SmoothCcTensor.inner_def, inner_sub_right,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def, cc_pair_split,
    operatorFieldApplication_add_left]
  simp_rw [← SmoothCcTensor.inner_def]
  rw [inner_add_right, sub_sub]
  rfl

theorem cc_lap_pair
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor q 0 0,
      tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (scalarLapDiffCc (I := I) q h U).toFun ≤
        (δ / (1 - δ)) *
            ‖SmoothCcTensor.toL2
              (iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 +
          C * ((∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
            (∑ j ∈ Finset.range (n + 2),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖)) :=
  metricSlot_energy_le q h 0 n (scalarLapDiffCc q h) (scalarLapDiffDrift q h)
    (scalarLapDiffCc_divergence q h) k htie hδ_lt hδ_nn hδ

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceCast_apply
    (q h : SmoothRiemannianMetric I M) (W : SmoothCcTensor q 0 2) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (operatorFieldApply (I := I) (M := M) q 2 0
              (traceCast (I := I) q h) W).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                W.toSection x)
              (unitZeroSec (I := I) (M := M) x)))
        (fun i => Fin.elim0 i) := by
  rw [operatorFieldApplication_toSection, traceCast,
    SmoothCcTensor.retag_toSection, pureTrace_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem scalarTrace_apply
    (q h : SmoothRiemannianMetric I M) (W : SmoothCcTensor q 0 2) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (operatorFieldApply (I := I) (M := M) q 2 0
              (scalarTraceCoeff (I := I) q h) W).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                W.toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i) -
        Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) q 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                W.toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i) := by
  rw [scalarTraceCoeff, operatorFieldApplication_sub_left]
  have h_sec :
      (operatorFieldApply (I := I) (M := M) q 2 0 (traceCast (I := I) q h) W -
          operatorFieldApply (I := I) (M := M) q 2 0
            (pureTrace q q 0) W).toSection x =
        (operatorFieldApply (I := I) (M := M) q 2 0 (traceCast (I := I) q h) W).toSection x -
          (operatorFieldApply (I := I) (M := M) q 2 0
            (pureTrace q q 0) W).toSection x := rfl
  rw [h_sec]
  rw [sub_apply, Tensor0SSpace.toModel_sub,
    sub_apply]
  rw [traceCast_apply (I := I) (M := M) q h W x]
  rw [operatorFieldApplication_toSection, pureTrace_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem connTrace_apply
    (q h : SmoothRiemannianMetric I M) (W : SmoothCcTensor q 0 1) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (operatorFieldApply (I := I) (M := M) q 1 0
              (connTraceCoeff (I := I) q h) W).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
                connectionDifferenceFib (I := I) h q x)
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
                  W.toSection x)
                (unitZeroSec (I := I) (M := M) x))))
        (fun i => Fin.elim0 i) := by
  rw [connTraceCoeff, operatorFieldApplication_toSection, operatorFieldComposition_toSection, traceCast,
    SmoothCcTensor.retag_toSection, pureTrace_toSection,
    connectionDifferenceSection_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarLapDiff_apply
    (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 0) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (scalarLapDiffCc (I := I) q h U).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      (Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                (iteratedCovGrad (I := I) q 0 0 2 U).toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i) -
        Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) q 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                (iteratedCovGrad (I := I) q 0 0 2 U).toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i)) -
        Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
                connectionDifferenceFib (I := I) h q x)
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
                  (iteratedCovGrad (I := I) q 0 0 1 U).toSection x)
                (unitZeroSec (I := I) (M := M) x))))
          (fun i => Fin.elim0 i) := by
  rw [scalarLapDiffCc]
  have h_sec :
      (operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 2 U) -
          operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 1 U)).toSection x =
        (operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 2 U)).toSection x -
          (operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 1 U)).toSection x := rfl
  rw [h_sec, sub_apply, Tensor0SSpace.toModel_sub,
    sub_apply]
  rw [scalarTrace_apply (I := I) (M := M) q h
      (iteratedCovGrad (I := I) q 0 0 2 U) x,
    connTrace_apply (I := I) (M := M) q h
      (iteratedCovGrad (I := I) q 0 0 1 U) x]

end DifferentialGeometry.Analysis.Spectral

end
