/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.ForcingFirstOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.FirstOrderBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Solution.DenseNonlinearity
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
    DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

theorem ricciDeTurckRemainderZeroOrderPathIntegral_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ A →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hcoeff⟩ :=
    ricciDeTurckRemainderZeroOrderCoefficient_h1_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ₀ δ₀ := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt
  have hBA : 0 ≤ B0 R + B1 R * A :=
    add_nonneg (hB0 R hR) (mul_nonneg (hB1 R hR) hA)
  have hpath := pathIntegralCoeffField_jetL2_le g₀ 2 2 (Finset.range (1 + 1))
    (fun s => ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
    (metricPerturbationPathDomain δ₀ δ₀) metricPerturbationPathDomain_isOpen hSI
    (ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ')
    (hcoeff T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3')
  simpa only [ricciDeTurckRemainderZeroOrderPathIntegral] using hpath

theorem ricciDeTurckRemainderZeroOrderPathIntegral_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T) δ₀)
        (hδ' : metricCauchySchwarzBound g₀
          (ccTensorBilinSymm g₀ T') δ₀)
        (R : ℝ), 0 ≤ R →
        ‖ccTensorToHs g₀ 2 (3 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs g₀ 2 (3 : ℝ) T'‖ ≤ R →
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad g₀ 2 2 i
            (ricciDeTurckRemainderZeroOrderPathIntegral g₀ g_bg T T'
              hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤ (B R) ^ 2 := by
  obtain ⟨B₀, B₁, h₀, h₁, h⟩ :=
    ricciDeTurckRemainderZeroOrderPathIntegral_h1_tame_bound hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  refine ⟨fun R => B₀ R + B₁ R * R,
    fun R hR => add_nonneg (h₀ R hR) (mul_nonneg (h₁ R hR) hR), ?_⟩
  intro T T' hδ hδ' R hR hT hT'
  exact h T T' hδ hδ' R R hR hR
    ((ccToHs_norm_mono g₀ 2 (by norm_num : (2 : ℝ) ≤ 3) T).trans hT)
    ((ccToHs_norm_mono g₀ 2 (by norm_num : (2 : ℝ) ≤ 3) T').trans hT') hT hT'

theorem ricciDeTurckRemainderDifference_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ ρ Ctop : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w =
            smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w =
            smoothCcTensorBilinForm (I := I) g₀ T' x w v)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R : ℝ), 0 ≤ R → R ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ₀_lt hδ -
              deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ₀_lt hδ') -
            rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T'))‖ ≤
          Ctop * R *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
            B0 R *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ +
            B1 R *
                (‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ +
                  ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖) *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
  obtain ⟨ρ, Ctop, Clow, Ccoef, hρ, hCtop, hClow, hCcoef, hrem⟩ :=
    DifferentialGeometry.PDE.RicciFlow.rem_h1_of_jets
      (I := I) (M := M) hDim g₀ g_bg
  obtain ⟨Z0, Z1, hZ0, hZ1, hzero⟩ :=
    ricciDeTurckRemainderZeroOrderPathIntegral_h1_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  obtain ⟨O0, O1, hO0, hO1, hone⟩ :=
    ricciDeTurckRemainderFirstOrderPathIntegral_h2_tame_bound (E := E) (H := H) (I := I) (M := M)
      hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  let B0 : ℝ → ℝ := fun R => Clow + Ccoef * (Z0 R + O0 R)
  let B1 : ℝ → ℝ := fun R => Ccoef * (Z1 R + O1 R)
  have hB0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R := by
    intro R hR
    exact add_nonneg hClow
      (mul_nonneg hCcoef (add_nonneg (hZ0 R hR) (hO0 R hR)))
  have hB1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R := by
    intro R hR
    exact mul_nonneg hCcoef (add_nonneg (hZ1 R hR) (hO1 R hR))
  refine ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, ?_⟩
  intro T T' hTsymm hT'symm hδ hδ' R hR hRρ hT2 hT2'
  let A : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ +
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖
  have hA : 0 ≤ A := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT3 : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ A := by
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hT3' : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ A := by
    exact le_add_of_nonneg_left (norm_nonneg _)
  let A0 : ℝ := Z0 R + Z1 R * A
  let A1 : ℝ := O0 R + O1 R * A
  have hA0 : 0 ≤ A0 :=
    add_nonneg (hZ0 R hR) (mul_nonneg (hZ1 R hR) hA)
  have hA1 : 0 ≤ A1 :=
    add_nonneg (hO0 R hR) (mul_nonneg (hO1 R hR) hA)
  have hΦ0 : (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 j
        (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
          hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤ A0 ^ 2 := by
    simpa only [A0] using
      hzero T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3'
  have hΦ1 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 3 2 j
        (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
          hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤ A1 ^ 2 := by
    simpa only [A1] using
      hone T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3'
  have hout := hrem T T' hTsymm hT'symm hδ₀_lt hδ
    hδ₀_lt hδ' hR hRρ hT2 hT2' A0 A1 hA0 hA1 hΦ0 hΦ1
  calc
    _ ≤ Ctop * R *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
        (Clow + Ccoef * (A0 + A1)) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := hout
    _ = Ctop * R *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
        B0 R *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ +
        B1 R * A *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
      simp only [A0, A1, B0, B1]
      ring

theorem deTurckSmoothRemainder_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ ρ Ctop : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w =
            smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w =
            smoothCcTensorBilinForm (I := I) g₀ T' x w v)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R : ℝ), 0 ≤ R → R ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 1) T'‖ ≤ R →
        ‖deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg 1 T hδ₀_lt hδ -
            deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg 1 T'
              hδ₀_lt hδ'‖ ≤
          Ctop * R *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2
                (((1 : ℕ) : ℝ) + 2) (T - T')‖ +
            B0 R *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2
                (((1 : ℕ) : ℝ) + 1) (T - T')‖ +
            B1 R *
                (‖ccTensorToHs (I := I) (M := M) g₀ 2
                    (((1 : ℕ) : ℝ) + 2) T‖ +
                  ‖ccTensorToHs (I := I) (M := M) g₀ 2
                    (((1 : ℕ) : ℝ) + 2) T'‖) *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2
                (((1 : ℕ) : ℝ) + 1) (T - T')‖ := by
  obtain ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, hrem⟩ :=
    ricciDeTurckRemainderDifference_h1_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  refine ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, ?_⟩
  intro T T' hTsymm hT'symm hδ hδ' R hR hRρ hT2 hT2'
  have horder1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  have horder2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  have horder3 : ((1 : ℕ) : ℝ) + 2 = 3 := by norm_num
  rw [horder2] at hT2 hT2'
  have hraw := hrem T T' hTsymm hT'symm hδ hδ' R hR hRρ hT2 hT2'
  rw [← horder1, ← horder2, ← horder3] at hraw
  rw [deTurckSmoothN_sub_eq_ccTensorToHs_remainderSub
    (I := I) (M := M) g₀ g_bg 1 T T' hδ₀_lt hδ hδ₀_lt hδ']
  rw [deTurckSmoothRemainderDiff_eq_termDiff_sub_connLapDiff
    (I := I) g₀ g_bg T T' hδ₀_lt hδ hδ₀_lt hδ']
  exact hraw

theorem deTurckRemainderOnSmoothCore_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ ρ Ctop : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
            metricCauchySchwarzBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (x y : smoothCore (I := I) (M := M) g₀ R),
        ‖deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ₀_lt hreal x -
            deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ₀_lt hreal y‖ ≤
          Ctop * R *
              ‖(x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - y.1.1‖ +
            B0 R *
              ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                ((x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ +
            B1 R *
                (‖(x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                    (((1 : ℕ) : ℝ) + 2))‖ +
                  ‖(y.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                    (((1 : ℕ) : ℝ) + 2))‖) *
              ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                ((x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ := by
  obtain ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, hsmooth⟩ :=
    deTurckSmoothRemainder_h1_tame_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_nonneg hδ₀_lt
  refine ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, ?_⟩
  intro R hR hRρ hreal x y
  let X : SmoothCcTensor g₀ 0 2 := coreRep g₀ x
  let Y : SmoothCcTensor g₀ 0 2 := coreRep g₀ y
  let S : SmoothCcTensor g₀ 0 2 := ccTensor02Symm (I := I) (M := M) g₀ X
  let S' : SmoothCcTensor g₀ 0 2 := ccTensor02Symm (I := I) (M := M) g₀ Y
  have hS2 : ‖ccTensorToHs (I := I) (M := M) g₀ 2
      (((1 : ℕ) : ℝ) + 1) S‖ ≤ R := by
    simpa only [S, X] using coreSymm_h2 (I := I) (M := M) g₀ x
  have hS2' : ‖ccTensorToHs (I := I) (M := M) g₀ 2
      (((1 : ℕ) : ℝ) + 1) S'‖ ≤ R := by
    simpa only [S', Y] using coreSymm_h2 (I := I) (M := M) g₀ y
  have hδS := hreal S hS2
  have hδS' := hreal S' hS2'
  have hbase := hsmooth S S'
    (fun z v w => smoothCcTensorBilinForm_ccTensor02Symm_symm (I := I) (M := M) g₀ X z v w)
    (fun z v w => smoothCcTensorBilinForm_ccTensor02Symm_symm (I := I) (M := M) g₀ Y z v w)
    hδS hδS' R hR hRρ hS2 hS2'
  have hS3 :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 2) S‖ ≤
        ‖(x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))‖ := by
    calc
      _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 2) X‖ := by
        simpa only [S] using
          norm_ccTensorToHs_ccTensor02Symm_le
            (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) X
      _ = _ := by simp only [X, coreRep_spec]
  have hS3' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 2) S'‖ ≤
        ‖(y.1.1 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))‖ := by
    calc
      _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 2) Y‖ := by
        simpa only [S'] using
          norm_ccTensorToHs_ccTensor02Symm_le
            (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) Y
      _ = _ := by simp only [Y, coreRep_spec]
  have hdiff3 :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 2) (S - S')‖ ≤
        ‖(x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
          (((1 : ℕ) : ℝ) + 2)) - y.1.1‖ := by
    calc
      _ = ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 2)
          (ccTensor02Symm (I := I) (M := M) g₀ (X - Y))‖ := by
        simp only [S, S', ← ccTensor02Symm_sub]
      _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2
          (((1 : ℕ) : ℝ) + 2) (X - Y)‖ :=
        norm_ccTensorToHs_ccTensor02Symm_le
          (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) (X - Y)
      _ = _ := by
        simp only [ccTensorToHs_sub, X, Y, coreRep_spec]
  have hdiff2 :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 1) (S - S')‖ ≤
        ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          ((x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
            (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ := by
    calc
      _ = ‖ccTensorToHs (I := I) (M := M) g₀ 2 (((1 : ℕ) : ℝ) + 1)
          (ccTensor02Symm (I := I) (M := M) g₀ (X - Y))‖ := by
        simp only [S, S', ← ccTensor02Symm_sub]
      _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2
          (((1 : ℕ) : ℝ) + 1) (X - Y)‖ :=
        norm_ccTensorToHs_ccTensor02Symm_le
          (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) (X - Y)
      _ = ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          (ccTensorToHs (I := I) (M := M) g₀ 2
            (((1 : ℕ) : ℝ) + 2) (X - Y))‖ := by
        rw [tensorHsInclusion_ccTensorToHs]
      _ = _ := by
        simp only [ccTensorToHs_sub, X, Y, coreRep_spec]
  have hcoreX :
      deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ₀_lt hreal x =
        deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg 1 S hδ₀_lt hδS := by
    rfl
  have hcoreY :
      deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ₀_lt hreal y =
        deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg 1 S'
          hδ₀_lt hδS' := by
    rfl
  rw [hcoreX, hcoreY]
  refine hbase.trans ?_
  have htop := mul_le_mul_of_nonneg_left hdiff3 (mul_nonneg hCtop hR)
  have hlow := mul_le_mul_of_nonneg_left hdiff2 (hB0 R hR)
  have hhigh := add_le_add hS3 hS3'
  have hprod := mul_le_mul hhigh hdiff2 (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmixed :
      B1 R *
          (‖ccTensorToHs (I := I) (M := M) g₀ 2
              (((1 : ℕ) : ℝ) + 2) S‖ +
            ‖ccTensorToHs (I := I) (M := M) g₀ 2
              (((1 : ℕ) : ℝ) + 2) S'‖) *
        ‖ccTensorToHs (I := I) (M := M) g₀ 2
          (((1 : ℕ) : ℝ) + 1) (S - S')‖ ≤
      B1 R *
          (‖(x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2))‖ +
            ‖(y.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2))‖) *
        ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          ((x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
            (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ := by
    calc
      _ = B1 R *
          ((‖ccTensorToHs (I := I) (M := M) g₀ 2
                (((1 : ℕ) : ℝ) + 2) S‖ +
              ‖ccTensorToHs (I := I) (M := M) g₀ 2
                (((1 : ℕ) : ℝ) + 2) S'‖) *
            ‖ccTensorToHs (I := I) (M := M) g₀ 2
              (((1 : ℕ) : ℝ) + 1) (S - S')‖) := by ring
      _ ≤ B1 R *
          ((‖(x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2))‖ +
              ‖(y.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((x.1.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖) :=
        mul_le_mul_of_nonneg_left hprod (hB1 R hR)
      _ = _ := by ring
  exact add_le_add (add_le_add htop hlow) hmixed

end DifferentialGeometry.PDE.RicciFlow

end
