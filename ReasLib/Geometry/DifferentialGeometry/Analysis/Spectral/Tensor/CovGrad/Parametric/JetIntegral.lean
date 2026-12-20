/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CoefficientIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.SmoothFamily
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CovariantDerivativePathIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedCovGrad_path_comm
    (g₀ : SmoothRiemannianMetric I M) (r s i : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ) :
    iteratedCovGrad (I := I) g₀ r s i
        (pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint) =
      pathIntegralCoeffField (I := I) (M := M) g₀ r (s + i)
        (fun t => iteratedCovGrad g₀ r s i (Φ t)) S hS hSI
        (covGrad_iter_joint g₀ r s i Φ S hjoint) := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [iteratedCovGrad_succ, ih]
    exact covGrad_pathIntegral_comm g₀ r (s + j)
      (fun t => iteratedCovGrad g₀ r s j (Φ t)) S hS hSI
      (covGrad_iter_joint g₀ r s j Φ S hjoint)
      (covGrad_iter_joint g₀ r s (j + 1) Φ S hjoint)

omit [NeZero (Module.finrank ℝ E)] in
/-- A uniform bound for a finite collection of derivative energies passes to
the averaged section. The orders need not form an initial segment. -/
theorem pathIntegralCoeffField_jetL2_le
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (orders : Finset ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ) (hS : IsOpen S)
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ)
    {B : ℝ}
    (hΦjet : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ i ∈ orders,
        ‖iteratedCovGrad (I := I) g₀ r s i (Φ t)‖ ^ 2) ≤ B) :
    (∑ i ∈ orders,
      ‖iteratedCovGrad (I := I) g₀ r s i
        (pathIntegralCoeffField (I := I) (M := M) g₀ r s Φ S hS hSI hjoint)‖ ^ 2) ≤ B := by
  let Ψ := fun (i : ℕ) (t : ℝ) => iteratedCovGrad g₀ r s i (Φ t)
  have hji : ∀ i, JointlySmoothCcTensorFamily g₀ r (s + i) S (Ψ i) :=
    fun i => covGrad_iter_joint g₀ r s i Φ S hjoint
  refine le_trans ?_ (sum_normSq_pathIntegralCoeffField_le g₀ orders (fun _ => r)
    (fun i => s + i) Ψ S hS hSI hji hΦjet)
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    congrArg (fun V => ‖V‖ ^ 2)
      (iteratedCovGrad_path_comm g₀ r s i Φ S hS hSI hjoint))

end DifferentialGeometry.Integral.L2
