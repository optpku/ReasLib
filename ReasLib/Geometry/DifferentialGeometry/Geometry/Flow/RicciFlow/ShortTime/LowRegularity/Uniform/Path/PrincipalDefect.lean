/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.InverseThirdOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalPath.Decomposition

/-!
# Principal coefficient along perturbation paths

The same inverse-metric estimate gives pointwise control on an H² ball and
jet bounds at either order. Averaging uses the pointwise radius independently
of the order of the derivative sum.
-/

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Topology DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

theorem principalDefect_path_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (_hδ_lt : δ < 1)
          (hδ : gFibreOpBound g (ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (_hδ'_lt : δ' < 1)
          (hδ' : gFibreOpBound g (ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ i ∈ Finset.range 3,
                ‖iteratedCovGrad (I := I) g 4 2 i
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C * R) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hinv⟩ :=
    exists_inverseMetricDifferenceSlotCoefficient_secondOrder_bound_uniform hDim gBase hΛ
  refine ⟨ρ, Real.sqrt (principalDefectJetC (E := E)) * C, hρ,
    mul_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R _ hRρ hT hT' s hs0 hs1
  refine principalDefect_path_bounds g 2 (ρ := ρ) hC ?_ T T' hδ_lt hδ hδ'_lt hδ'
    hRρ hT hT' ?_ ?_ ⟨hs0, hs1⟩
  · simpa only [Nat.cast_ofNat, covariantJetNormSq, Nat.reduceAdd] using hinv g hEq hjet
  · simpa only [Nat.cast_ofNat] using hT
  · simpa only [Nat.cast_ofNat] using hT'

theorem principalDefect_path_h3_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (_hδ_lt : δ < 1)
          (hδ : gFibreOpBound g (ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (_hδ'_lt : δ' < 1)
          (hδ' : gFibreOpBound g (ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ i ∈ Finset.range 4,
                ‖iteratedCovGrad (I := I) g 4 2 i
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C *
                  (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖)) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hinv⟩ :=
    inv_coeff_h3_uniform hDim gBase hΛ
  refine ⟨ρ, Real.sqrt (principalDefectJetC (E := E)) * C, hρ,
    mul_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R _ hRρ hT hT' s hs0 hs1
  refine principalDefect_path_bounds g 3 (ρ := ρ) hC ?_ T T' hδ_lt hδ hδ'_lt hδ'
    hRρ hT hT' ?_ ?_ ⟨hs0, hs1⟩
  · simpa only [Nat.cast_ofNat, covariantJetNormSq, Nat.reduceAdd] using hinv g hEq hjet
  · rw [Nat.cast_ofNat]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [Nat.cast_ofNat]
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem principalDefect_average_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (hδ_lt : δ < 1)
          (hδ : gFibreOpBound g (ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (hδ'_lt : δ' < 1)
          (hδ' : gFibreOpBound g (ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((rhsTopPathIntegral (I := I) (M := M) g T T'
                      hδ_lt hδ hδ'_lt hδ' -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ i ∈ Finset.range 3,
                ‖iteratedCovGrad (I := I) g 4 2 i
                  (rhsTopPathIntegral (I := I) (M := M) g T T'
                      hδ_lt hδ hδ'_lt hδ' -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C * R) ^ 2 := by
  classical
  obtain ⟨ρ, C, hρ, hC, hdev⟩ :=
    principalDefect_path_h2_uniform (I := I) (M := M) hDim gBase hΛ
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
  exact top_path_dev_of_bound g 2 T T' hδ_lt hδ hδ'_lt hδ' (mul_nonneg hC hR)
    (fun _ hs => hdev g hEq hjet T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' hs.1 hs.2)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
