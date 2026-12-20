/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.SmoothTensor
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.ContractionJetTower
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.Proportional
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.ContractionLeibnizGrid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.DifferentialOperatorProportionalBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Algebra
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.DifferentiatedTower

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

variable (g : SmoothRiemannianMetric I M)
  {X Y : Π b : M, TangentSpace I b}
  (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
  (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))

noncomputable def diffCurvPhi0Fib (g : SmoothRiemannianMetric I M)
    (X Y : Π b : M, TangentSpace I b) (r : ℕ) (x : M) : TensorRSSpace r r I x :=
  (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from
    riemannOp (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g)) x (X x)
      (Y x) :
    TensorRSSpace r r I x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem diffCurvPhi0Fib_contMDiff (g : SmoothRiemannianMetric I M)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (r : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r r ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r r ℝ E)
        (E := fun z : M => TensorRSSpace r r I z)
        x (diffCurvPhi0Fib (I := I) (M := M) g X Y r x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel r ℝ E) (V₁ := fun x : M => Tensor0SSpace r I x)
    (F₂ := Tensor0SModel r ℝ E) (V₂ := fun x : M => Tensor0SSpace r I x)
    (φ := fun x => (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from
      diffCurvPhi0Fib (I := I) (M := M) g X Y r x))
  intro Z
  have heq : (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
      (E := fun z : M => Tensor0SSpace r I z) x
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from
        diffCurvPhi0Fib (I := I) (M := M) g X Y r x) (Z x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
      (E := fun z : M => Tensor0SSpace r I z) x
      (riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
        (fun b => X b) (fun b => Y b) (fun b => Z b) x)) := by
    funext x
    rw [show (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from
        diffCurvPhi0Fib (I := I) (M := M) g X Y r x) =
      riemannOp (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
        x (X x) (Y x) from rfl]
    rw [riemannOp_apply_smooth
      (cov := Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
      hX hY Z.contMDiff]
  rw [heq]
  exact riemannSec_contMDiff
    (cov := Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
    hX hY Z.contMDiff

noncomputable def diffCurvPhi0 (g : SmoothRiemannianMetric I M)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (r : ℕ) : SmoothCcTensor g r r where
  toSection :=
    { toFun := fun x : M => diffCurvPhi0Fib (I := I) (M := M) g X Y r x
      contMDiff_toFun := diffCurvPhi0Fib_contMDiff (I := I) (M := M) g hX hY r }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem curvatureContraction_eq_operatorFieldApply (g : SmoothRiemannianMetric I M)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (r : ℕ) (W : SmoothCcTensor g 0 r) :
    curvatureContraction g r W hX hY =
      operatorFieldApply (I := I) (M := M) g r r (diffCurvPhi0 (I := I) (M := M) g hX hY r) W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro d
  change (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
      (curvatureContraction g r W hX hY).toSection x) d =
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from
        riemannOp (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
          x (X x) (Y x))
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) d)
  rw [curvatureContraction_toSection_apply]
  obtain ⟨dSec, hdSec⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel 0 ℝ E) (V := fun y : M => Tensor0SSpace 0 I y) (n := (⊤ : ℕ∞)) x d
  have hWd_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
        (E := fun z : M => Tensor0SSpace r I z) y
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace r I y from W.toSection y) (dSec y))) :=
    ContMDiff.clm_bundle_apply (b := id) W.toSection.contMDiff dSec.contMDiff
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
        riemannOp (tensorCov (I := I) g 0 r) x (X x) (Y x) (W.toSection x)) d =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
        riemannSec (tensorCov (I := I) g 0 r) (fun b => X b) (fun b => Y b)
          (fun b => W.toSection b) x) (dSec x) from by
    rw [riemannOp_apply_smooth (cov := tensorCov (I := I) g 0 r) hX hY W.toSection.contMDiff]
    rw [show d = dSec x from hdSec.symm]]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
        riemannSec (tensorCov (I := I) g 0 r) (fun b => X b) (fun b => Y b)
          (fun b => W.toSection b) x) (dSec x) =
      riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
          (fun b => X b) (fun b => Y b)
          (HomConnection.pairedSection (M := M) (U := fun z : M => Tensor0SSpace 0 I z)
            (V := fun z : M => Tensor0SSpace r I z) (fun b => W.toSection b) (fun b => dSec b)) x -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x)
          (riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g))
            (fun b => X b) (fun b => Y b) (fun b => dSec b) x) from
    HomConnection.riemannSec_homBundle_apply_eq I M
      (Tensor0SModel 0 ℝ E) (fun z : M => Tensor0SSpace 0 I z)
      (Tensor0SModel r ℝ E) (fun z : M => Tensor0SSpace r I z)
      (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g))
      (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
      ⟨fun b => X b, hX⟩ ⟨fun b => Y b, hY⟩ W.toSection dSec x]
  rw [show riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g))
        (fun b => X b) (fun b => Y b) (fun b => dSec b) x = 0 from
    riemannSec_tensor0SCov_zero_eq_zero (I := I) (M := M) g ⟨fun b => X b, hX⟩ ⟨fun b => Y b, hY⟩
      (fun b => dSec b) dSec.contMDiff x]
  rw [map_zero, sub_zero]
  rw [show (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from
        riemannOp (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
          x (X x) (Y x))
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) d) =
      riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
          (fun b => X b) (fun b => Y b)
          (HomConnection.pairedSection (M := M) (U := fun z : M => Tensor0SSpace 0 I z)
            (V := fun z : M => Tensor0SSpace r I z) (fun b => W.toSection b) (fun b => dSec b)) x
              from by
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) d =
        HomConnection.pairedSection (M := M) (U := fun z : M => Tensor0SSpace 0 I z)
          (V := fun z : M => Tensor0SSpace r I z) (fun b => W.toSection b) (fun b => dSec b) x
            from by
      rw [HomConnection.pairedSection_apply, show d = dSec x from hdSec.symm]]
    rw [riemannOp_apply_smooth
      (cov := Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g)) hX hY
      (show ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
        (fun y : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
          (E := fun z : M => Tensor0SSpace r I z) y
          (HomConnection.pairedSection (M := M) (U := fun z : M => Tensor0SSpace 0 I z)
            (V := fun z : M => Tensor0SSpace r I z) (fun b => W.toSection b) (fun b => dSec b) y))
        from hWd_smooth)]]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem curvatureContraction_isPointwiseLinearLocal :
    DifferentialGeometry.Integral.Connection.IsPointwiseLinearLocalOperator g (fixedCoeffTowerOp g (diffCurvPhi0 g hX hY)) where
  linear := by
    intro r c₁ c₂ W₁ W₂ x
    simp only [fixedCoeffTower_base_operatorFieldApply, Nat.add_zero,
      ← curvatureContraction_eq_operatorFieldApply, curvatureContraction_toSection_apply]
    rw [show (c₁ • W₁ + c₂ • W₂).toSection x = c₁ • W₁.toSection x + c₂ • W₂.toSection x from by
      rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
        SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
        SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]]
    rw [map_add, map_smul, map_smul]
  locality := by
    intro r W₁ W₂ x hx
    simp only [fixedCoeffTower_base_operatorFieldApply, Nat.add_zero,
      ← curvatureContraction_eq_operatorFieldApply, curvatureContraction_toSection_apply, hx]

omit [NeZero (Module.finrank ℝ E)] in
theorem
    exists_riemannianFiberNormSq_iteratedCovGrad_curvatureContraction_kappaGrid_le_of_construction
    (s : ℕ) :
    ∃ kappa : ℕ → ℕ → ℝ, (∀ p r, 0 ≤ kappa p r) ∧
      ∀ (Z : SmoothCcTensor g 0 s) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
            ((iteratedCovGrad g 0 s j
              (curvatureContraction (I := I) (M := M) g s Z hX hY)).toSection
              x) ≤
          (4 : ℝ) ^ j * gridWindowSum kappa 0 s j *
            ∑ q ∈ Finset.range (j + 1),
              riemannianFiberNormSq (I := I) (M := M) g 0 (s + q) x
                ((iteratedCovGrad g 0 s q Z).toSection x) := by
  let Φ := fixedCoeffDiffOp g (diffCurvPhi0 g hX hY)
  refine ⟨Φ.kappa, Φ.kappa_nonneg, fun Z j x => ?_⟩
  rw [curvatureContraction_eq_operatorFieldApply]
  exact fixedCoeffDiffOp_iteratedCovGrad_singleSum_le g (diffCurvPhi0 g hX hY) x s Z j

end Spectral
end Analysis
end DifferentialGeometry

end
