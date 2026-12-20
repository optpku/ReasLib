/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.SobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.FluxJetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeDependentApplication
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem lapHs_dyn_on
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) {tau : ℝ}
    (hreg : ∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular)
    (m k : ℕ)
    (U : ℝ → TensorHs (g_fam (T : ℝ)) 0 0
      ((m : ℝ) + 2))
    (hU : ContDiffOn ℝ k U (Set.Ioo (0 : ℝ) tau)) :
    ContDiffOn ℝ k
      (fun s => lapDiffHs (g_fam (T : ℝ))
        (g_fam ((T : ℝ) - s)) m (U s))
      (Set.Ioo (0 : ℝ) tau) := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let D₂ := iterCovGradHs q 0 2 m (σ := (m : ℝ) + 2) (by norm_num)
  let D₁ := iterCovGradHs q 0 1 m (σ := (m : ℝ) + 2) (by norm_num)
  let V₂ : ℝ → TensorHs q 0 (0 + 2) (m : ℝ) :=
    fun s => D₂ (U s)
  let V₁ : ℝ → TensorHs q 0 (0 + 1) (m : ℝ) :=
    fun s => D₁ (U s)
  have hV₂ : ContDiffOn ℝ k V₂ (Set.Ioo (0 : ℝ) tau) := D₂.contDiff.comp_contDiffOn hU
  have hV₁ : ContDiffOn ℝ k V₁ (Set.Ioo (0 : ℝ) tau) := D₁.contDiff.comp_contDiffOn hU
  have hback : Set.Ioo (0 : ℝ) tau ⊆
      {s : ℝ | (T : ℝ) - s ∈ D.regular} := by
    intro s hs
    exact hreg s ⟨hs.1.le, hs.2.le⟩
  have h₂ := appHs_dyn_fin q 2 0 m k
    (fun s => scalarTraceCoeff q (g_fam ((T : ℝ) - s)))
    isOpen_Ioo
    (scalarTrace_rev_on g_fam hG q (T : ℝ) hback) V₂ hV₂
  have h₁ := appHs_dyn_fin q 1 0 m k
    (fun s => connTraceCoeff q (g_fam ((T : ℝ) - s)))
    isOpen_Ioo
    (connTrace_rev_on g_fam hG q (T : ℝ) hback) V₁ hV₁
  exact h₂.sub h₁

theorem lapDiffHs_path_cd
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ (m : ℕ)
        (U : TensorHs (g_fam (T : ℝ)) 0 0
          ((m : ℝ) + 2)),
        ContDiffOn ℝ ∞
          (fun s => lapDiffHs (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) m U)
          (Set.Icc (0 : ℝ) tau) := by
  classical
  obtain ⟨tau, htau, htau_one, hreg, _⟩ :=
    lapDiffHs_norm g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, ?_⟩
  intro m U
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let V₂ := iterCovGradHs q 0 2 m (σ := (m : ℝ) + 2) (by norm_num) U
  let V₁ := iterCovGradHs q 0 1 m (σ := (m : ℝ) + 2) (by norm_num) U
  have h₂ := appHs_path_cd q 2 0 m
    (fun t => scalarTraceCoeff q (g_fam t))
    D.regular_isOpen (scalarTrace_joint g_fam hG q) V₂
  have h₁ := appHs_path_cd q 1 0 m
    (fun t => connTraceCoeff q (g_fam t))
    D.regular_isOpen (connTrace_joint g_fam hG q) V₁
  have hb : ContDiff ℝ ∞ (fun s : ℝ => (T : ℝ) - s) :=
    contDiff_const.sub contDiff_id
  have h₂b : ContDiffOn ℝ ∞
      (fun s => appHs q 2 0 m
        (scalarTraceCoeff q (g_fam ((T : ℝ) - s))) V₂)
      (Set.Icc (0 : ℝ) tau) := by
    with_unfolding_all
      exact h₂.comp hb.contDiffOn (fun s hs => hreg s hs)
  have h₁b : ContDiffOn ℝ ∞
      (fun s => appHs q 1 0 m
        (connTraceCoeff q (g_fam ((T : ℝ) - s))) V₁)
      (Set.Icc (0 : ℝ) tau) := by
    with_unfolding_all
      exact h₁.comp hb.contDiffOn (fun s hs => hreg s hs)
  exact h₂b.sub h₁b

theorem lapDiffHs_dyn_fin
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ a, 0 < a → a ≤ tau → ∀ (m k : ℕ)
        (U : ℝ → TensorHs (g_fam (T : ℝ)) 0 0
          ((m : ℝ) + 2)),
        ContDiffOn ℝ k U (Set.Ioo (0 : ℝ) a) →
        ContDiffOn ℝ k
          (fun s => lapDiffHs (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) m (U s))
          (Set.Ioo (0 : ℝ) a) := by
  classical
  obtain ⟨tau, htau, htau_one, hreg, _⟩ :=
    lapDiffHs_norm g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, ?_⟩
  intro a _ha hat m k U hU
  exact lapHs_dyn_on g_fam hG T (tau := a)
    (fun s hs => hreg s ⟨hs.1, hs.2.trans hat⟩) m k U hU

theorem lapDiffHs_dyn_cd
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ a, 0 < a → a ≤ tau → ∀ (m : ℕ)
        (U : ℝ → TensorHs (g_fam (T : ℝ)) 0 0
          ((m : ℝ) + 2)),
        ContDiffOn ℝ ∞ U (Set.Ioo (0 : ℝ) a) →
        ContDiffOn ℝ ∞
          (fun s => lapDiffHs (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) m (U s))
          (Set.Ioo (0 : ℝ) a) := by
  obtain ⟨tau, htau, htau_one, hreg, hfin⟩ :=
    lapDiffHs_dyn_fin g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, ?_⟩
  intro a ha hat m U hU
  rw [contDiffOn_infty] at hU ⊢
  intro k
  exact hfin a ha hat m k U (hU k)

end DifferentialGeometry.Analysis.Spectral

end
