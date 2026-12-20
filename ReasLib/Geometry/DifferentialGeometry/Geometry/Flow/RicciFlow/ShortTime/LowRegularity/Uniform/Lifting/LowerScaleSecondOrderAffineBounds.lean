/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.RemainderLadder
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Lifting.LowerScaleSecondOrderFibreBounds

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Topology DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem secondOrderAction_ladder_affine_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (hT : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            (hδ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) δ)
            (hδZ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) δ)
            (hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
            (m : ℕ),
              ‖ccTensorToHs (I := I) (M := M) g 2 (m : ℝ)
                  ((lowerScaleActionCoefficients (I := I) (M := M) g gBase T
                    (lt_of_le_of_lt hδ_le (by norm_num)) hδ hδZ).secondOrderAction
                      (I := I) (M := M) T)‖ ≤
                K * (δ / (1 - δ) ^ 2 + R) *
                    ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 2) T‖ +
                  Clower m *
                    (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖) *
                    ‖ccTensorToHs (I := I) (M := M) g 2 ((m : ℝ) + 1) T‖ := by
  classical
  obtain ⟨ρ, K, hρ, hK, hcap⟩ :=
    secondOrderCoefficient_fibre_bound_uniform (I := I) (M := M) hDim gBase hΛ
  refine ⟨ρ, K, hρ, hK, ?_⟩
  intro δ hδ_le hδ0 R hR0 hRρ g hEq hjet
  have hε : 0 ≤ K * (δ / (1 - δ) ^ 2 + R) :=
    mul_nonneg hK (add_nonneg (div_nonneg hδ0 (sq_nonneg _)) hR0)
  obtain ⟨Cop, hCop, hop⟩ :=
    secondOrderAction_ladder_of_fibre_bound hDim g gBase hδ0 hδ_le hε
  exact ⟨Cop, hCop, fun T hT hδ hδZ hT2 =>
    hop T hT hδ hδZ (hcap hδ_le hδ0 hR0 hRρ g hEq hjet T hT hδ hδZ hT2)⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
