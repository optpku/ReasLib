/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Algebra
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.BackgroundCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.PointwiseIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.ProductBounds

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open DifferentialGeometry.TensorMultilinear
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPath convexPerturbation
  convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (g0FlatCLM metricComparisonEndomorphism
  metricComparisonEndomorphism_apply metricComparisonEndomorphism_eq_diff_add_id metricComparisonDifferenceEndomorphism
  cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg =
      deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaC lieFirstOrderRhoSlot0
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)
        + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaC (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD lieFirstOrderRhoSlot0
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) lieFirstOrderRhoSlot1
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaF (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaCSwap (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap lieFirstOrderRhoSlot0
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaESwap lieFirstOrderRhoSlot1
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaFSwap (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) lieFirstOrderRhoSlot0
            (connectionDifferenceSection (I := I) g₁ g₀) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hCLM : ∀ D : Tensor0SSpace 3 I x,
      (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg).toSection x) D =
      (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaC lieFirstOrderRhoSlot0
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)
          + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaC (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD lieFirstOrderRhoSlot0
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) lieFirstOrderRhoSlot1
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaF (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀))
          + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
            (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
              (Equiv.refl (Fin 3))
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaCSwap
              (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap lieFirstOrderRhoSlot0
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaESwap lieFirstOrderRhoSlot1
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaFSwap
              (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀))
          + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) lieFirstOrderRhoSlot0
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D := by
    intro D
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective (𝕜 := ℝ) (I := I) (s := 2) (x := x)
    change Tensor0SSpace.toModel _ = Tensor0SSpace.toModel _
    apply ContinuousMultilinearMap.ext
    intro w
    exact lieFirstOrder_coeff_pieces_pointwise (I := I) (M := M) g₀ g₁ g_bg x D
      (fun j : Fin 2 => ((w j : E) : TangentSpace I x))
  exact ContinuousLinearMap.ext hCLM

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The Lie coefficient contains eleven connection pieces, two background
pieces and one mixed piece. A subadditive estimate on families specializes
both to a single metric and to a difference between metrics. -/
theorem deTurckLieFirstOrderCoeff_bound
    {ι : Type*} (g₀ : SmoothRiemannianMetric I M) (g₁ gB : ι → SmoothRiemannianMetric I M)
    (P : ℝ → (ι → SmoothCcTensor g₀ 3 2) → Prop)
    (hadd : ∀ {A B X Y}, P A X → P B Y → P (A + B) (X + Y))
    (hsub : ∀ {A B X Y}, P A X → P B Y → P (A + B) (X - Y))
    {C B G : ℝ}
    (hc : ∀ σ ρ, P C (fun t => deTurckLieTraceCoeffPiece g₀ (g₁ t) σ ρ
      (connectionDifferenceSection (g₁ t) g₀)))
    (hb : ∀ σ, P B (fun t => deTurckLieTraceCoeffPiece g₀ (g₁ t) σ (Equiv.refl _)
      (deTurckLieFirstOrderBackgroundCoefficient g₀ (g₁ t) (gB t))))
    (hg : P G (fun t => deTurckLieTraceCoeffPiece g₀ (g₁ t) lieFirstOrderSigmaC
      lieFirstOrderRhoSlot0 (deTurckLieFirstOrderBackgroundConnectionDifference g₀ (g₁ t) (gB t)))) :
    P (11 * C + 2 * B + G) (fun t => deTurckLieFirstOrderCoeff g₀ (g₁ t) (gB t)) := by
  have block := fun A D F J K =>
    hsub (hsub (hsub (hsub (hadd (hc A (Equiv.refl _)) (hb A))
      (hc D (Equiv.refl _))) (hc F lieFirstOrderRhoSlot0))
      (hc J lieFirstOrderRhoSlot1)) (hc K (Equiv.refl _))
  have h := hadd (hadd (hadd hg
      (block lieFirstOrderSigmaA lieFirstOrderSigmaC lieFirstOrderSigmaD
        (Equiv.refl _) lieFirstOrderSigmaF))
      (block lieFirstOrderSigmaASwap lieFirstOrderSigmaCSwap lieFirstOrderSigmaDSwap
        lieFirstOrderSigmaESwap lieFirstOrderSigmaFSwap))
      (hc (Equiv.refl _) lieFirstOrderRhoSlot0)
  convert h using 1
  · ring
  · funext t
    exact deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum g₀ (g₁ t) (gB t)

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem deTurckLieFirstOrderCoeff_le
    (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (p : SmoothCcTensor g₀ 3 2 → ℝ)
    (hadd : ∀ X Y, p (X + Y) ≤ p X + p Y)
    (hsub : ∀ X Y, p (X - Y) ≤ p X + p Y)
    {C B G : ℝ}
    (hc : ∀ σ ρ, p (deTurckLieTraceCoeffPiece g₀ g₁ σ ρ
      (connectionDifferenceSection g₁ g₀)) ≤ C)
    (hb : ∀ σ, p (deTurckLieTraceCoeffPiece g₀ g₁ σ (Equiv.refl _)
      (deTurckLieFirstOrderBackgroundCoefficient g₀ g₁ gB)) ≤ B)
    (hg : p (deTurckLieTraceCoeffPiece g₀ g₁ lieFirstOrderSigmaC lieFirstOrderRhoSlot0
      (deTurckLieFirstOrderBackgroundConnectionDifference g₀ g₁ gB)) ≤ G) :
    p (deTurckLieFirstOrderCoeff g₀ g₁ gB) ≤ 11 * C + 2 * B + G :=
  deTurckLieFirstOrderCoeff_bound (ι := Unit) g₀ (fun _ => g₁) (fun _ => gB)
    (fun c X => p (X ()) ≤ c)
    (fun {_ _ X Y} hx hy => (hadd (X ()) (Y ())).trans (add_le_add hx hy))
    (fun {_ _ X Y} hx hy => (hsub (X ()) (Y ())).trans (add_le_add hx hy))
    hc hb hg

/-- An additive map can evaluate a family, take a difference of two
members, or combine several members before the jet estimate is applied. -/
theorem deTurckLieFirstOrderCoeff_jet_le
    {ι : Type*} (g₀ : SmoothRiemannianMetric I M) (g₁ gB : ι → SmoothRiemannianMetric I M)
    (m : ℕ) (D : (ι → SmoothCcTensor g₀ 3 2) →+ SmoothCcTensor g₀ 3 2)
    {C B G : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hc : ∀ σ ρ, covariantJetNormSq g₀ m
      (D fun t => deTurckLieTraceCoeffPiece g₀ (g₁ t) σ ρ
        (connectionDifferenceSection (g₁ t) g₀)) ≤ C ^ 2)
    (hb : ∀ σ, covariantJetNormSq g₀ m
      (D fun t => deTurckLieTraceCoeffPiece g₀ (g₁ t) σ (Equiv.refl _)
        (deTurckLieFirstOrderBackgroundCoefficient g₀ (g₁ t) (gB t))) ≤ B ^ 2)
    (hg : covariantJetNormSq g₀ m
      (D fun t => deTurckLieTraceCoeffPiece g₀ (g₁ t) lieFirstOrderSigmaC lieFirstOrderRhoSlot0
        (deTurckLieFirstOrderBackgroundConnectionDifference g₀ (g₁ t) (gB t))) ≤ G ^ 2) :
    covariantJetNormSq g₀ m (D fun t => deTurckLieFirstOrderCoeff g₀ (g₁ t) (gB t)) ≤
      (11 * C + 2 * B + G) ^ 2 := by
  refine (deTurckLieFirstOrderCoeff_bound g₀ g₁ gB
    (fun c Z => 0 ≤ c ∧ covariantJetNormSq g₀ m (D Z) ≤ c ^ 2)
    ?_ ?_ (fun σ ρ => ⟨hC, hc σ ρ⟩) (fun σ => ⟨hB, hb σ⟩) ⟨hG, hg⟩).2
  · intro A B X Y hx hy
    rw [map_add]
    exact ⟨add_nonneg hx.1 hy.1, covariantJetNormSq_add_le_sq g₀ hx.1 hy.1 hx.2 hy.2⟩
  · intro A B X Y hx hy
    rw [map_sub]
    exact ⟨add_nonneg hx.1 hy.1, covariantJetNormSq_sub_le_sq g₀ hx.1 hy.1 hx.2 hy.2⟩

/-- Uniform trace and connection bounds control the full first-order piece.
The product estimate uses the squared fibre amplitudes directly. -/
theorem lieFirstOrderPiece_jet_bounds (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2)
    (i : ℕ) (C2 : ℕ → ℝ) (hC2 : OperatorFieldCompositionJetBound g₀ 3 4 2 C2)
    (ΛS ΛT FS FT W : ℝ) (hΛS : 0 ≤ ΛS) (hΛT : 0 ≤ ΛT)
    (hS0 : ∀ x, riemannianFiberNormSq g₀ 4 2 x ((traceHessianCoeff g₀ g₁).toSection x) ≤ ΛS)
    (hT0 : ∀ x, riemannianFiberNormSq g₀ 1 2 x (Ψ.toSection x) ≤ ΛT)
    (hFS : ∑ n ∈ Finset.range (i + 1),
      ‖iteratedCovGrad g₀ 4 2 n (traceHessianCoeff g₀ g₁)‖ ^ 2 ≤ FS * W)
    (hFT : ∑ l ∈ Finset.range (i + 1), ‖iteratedCovGrad g₀ 1 2 l Ψ‖ ^ 2 ≤ FT * W) :
    (∀ x, riemannianFiberNormSq g₀ 3 2 x
      ((deTurckLieTraceCoeffPiece g₀ g₁ σ ρ Ψ).toSection x) ≤
        ΛS * ((Module.finrank ℝ E : ℝ) ^ 2 * ΛT)) ∧
    ‖iteratedCovGrad g₀ 3 2 i (deTurckLieTraceCoeffPiece g₀ g₁ σ ρ Ψ)‖ ^ 2 ≤
      (diagonalGridGrowthFactor (E := E) i * (C2 i *
        (((Module.finrank ℝ E : ℝ) ^ 2 * ΛT) * FS + ΛS * ((Module.finrank ℝ E : ℝ) ^ 2 * FT)))) * W := by
  constructor
  · intro x
    refine (lieFirstOrder_piece_riemannianFiberNormSq_le g₀ g₁ σ ρ Ψ x).trans ?_
    rw [lieFirstOrder_riemannianFiberNormSq_dLTC_toSection_eq]
    exact mul_le_mul (hS0 x) (mul_le_mul_of_nonneg_left (hT0 x) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (riemannianFiberNormSq_nonneg g₀ 1 2 x _)) hΛS
  · have hdef : deTurckLieTraceCoeffPiece g₀ g₁ σ ρ Ψ =
        reindexCoefficientInputSlots g₀ 3 2
          (ccOperatorFieldComp g₀ 3 4 2
            (deTurckLieTraceCoeff g₀ g₁ σ)
            (slotExtend g₀ 2 3 (slotExtend g₀ 1 2 Ψ)))
          ρ := rfl
    rw [hdef, iteratedCovGrad_reindexCoefficientInputSlots, norm_reindexCoefficientInputSlots_eq]
    refine le_trans (hC2 _ _ i ΛS ((Module.finrank ℝ E : ℝ) ^ 2 * ΛT) (FS * W)
      ((Module.finrank ℝ E : ℝ) ^ 2 * (FT * W)) hΛS (mul_nonneg (sq_nonneg _) hΛT) ?_ ?_ ?_ ?_) (le_of_eq (by ring))
    · intro x
      rw [lieFirstOrder_riemannianFiberNormSq_dLTC_toSection_eq]
      exact hS0 x
    · intro x
      exact (lieFirstOrder_riemannianFiberNormSq_sE2_zero_le g₀ Ψ x).trans
        (mul_le_mul_of_nonneg_left (hT0 x) (sq_nonneg _))
    · exact (Finset.sum_congr rfl fun n _ =>
        lieFirstOrder_normSq_iteratedCovGrad_dLTC_eq g₀ g₁ σ n).le.trans hFS
    · refine (Finset.sum_le_sum fun l _ => lieFirstOrder_normSq_iteratedCovGrad_sE2_le g₀ Ψ l).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hFT (sq_nonneg _)

end DifferentialGeometry.Analysis.Sobolev

end
