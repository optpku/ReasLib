/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Coordinates.Ricci.Perturbation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry

attribute [local instance] Fintype.ofFinite Classical.propDecidable
namespace Analysis
namespace Spectral
namespace DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderTerm_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderTerm (I := I) g α i k y =
      chartRicciSecondOrderTerm (I := I) g α k i y := by
  classical
  rw [chartRicciSecondOrderTerm, chartRicciSecondOrderTerm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hT1 : (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α i k j) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g α k i j) y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsym : chartChristoffel (I := I) g α i k j =
        chartChristoffel (I := I) g α k i j :=
      funext (fun y' => chartChristoffel_symm (I := I) g α i k j y')
    rw [hsym]
  have hT2 : (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g α i j j) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartChristoffel (I := I) g α k j j) y) := by
    rw [sum_partialDeriv_eq_partialDeriv_sum_christ (I := I) g α i k hy,
        sum_partialDeriv_eq_partialDeriv_sum_christ (I := I) g α k i hy]
    exact partialDeriv_contractedChristoffel_swap (I := I) g α i k hy
  rw [hT1, hT2]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciFirstOrderTerm_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderTerm (I := I) g α i k y =
      chartRicciFirstOrderTerm (I := I) g α k i y := by
  classical
  rw [chartRicciFirstOrderTerm, chartRicciFirstOrderTerm]
  simp only [Finset.sum_sub_distrib]
  have hT3 : (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α j m j y *
            chartChristoffel (I := I) g α i k m y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α j m j y *
            chartChristoffel (I := I) g α k i m y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [chartChristoffel_symm (I := I) g α i k m]
  have hT4 : (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α k m j y *
            chartChristoffel (I := I) g α i j m y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i m j y *
            chartChristoffel (I := I) g α k j m y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  rw [hT3, hT4]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciTensor_diff_symm
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y =
      chartRicciTensor (I := I) g₁ α k i y - chartRicciTensor (I := I) g₂ α k i y := by
  rw [chartRicciTensor_symm (I := I) g₁ α i k hy,
      chartRicciTensor_symm (I := I) g₂ α i k hy]

def ricciDiffPrincipalSymbol (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₂ α j l y *
          (chartChristoffelBracketDeriv (I := I) g₁ α j i k l y -
            chartChristoffelBracketDeriv (I := I) g₂ α j i k l y) -
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₂ α j l y *
          (chartChristoffelBracketDeriv (I := I) g₁ α k i j l y -
            chartChristoffelBracketDeriv (I := I) g₂ α k i j l y))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ricciDiffPrincipalSymbol_def
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              (chartChristoffelBracketDeriv (I := I) g₁ α j i k l y -
                chartChristoffelBracketDeriv (I := I) g₂ α j i k l y) -
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              (chartChristoffelBracketDeriv (I := I) g₁ α k i j l y -
                chartChristoffelBracketDeriv (I := I) g₂ α k i j l y)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciDiffPrincipalSymbol_eq_invGram_weighted_d2_gram_diff
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₁ α l k)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₂ α l k)) y) +
               (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α l i)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α l i)) y) -
               (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₁ α i k)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₂ α i k)) y)) -
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₁ α l j)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₂ α l j)) y) +
               (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₁ α l i)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₂ α l i)) y) -
               (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₁ α i j)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₂ α i j)) y))) := by
  classical
  rw [ricciDiffPrincipalSymbol_def]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    simp only [chartChristoffelBracketDeriv]
    ring
  · congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    simp only [chartChristoffelBracketDeriv]
    ring

def chartRicciDiffFirstOrderRemainder (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (chartRicciSecondOrderTerm (I := I) g₁ α i k y -
      chartRicciSecondOrderTerm (I := I) g₂ α i k y) -
    ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderTerm_sub_eq_principalSymbol_add_remainder
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderTerm (I := I) g₁ α i k y -
        chartRicciSecondOrderTerm (I := I) g₂ α i k y =
      ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y +
        chartRicciDiffFirstOrderRemainder (I := I) g₁ g₂ α i k y := by
  rw [chartRicciDiffFirstOrderRemainder]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciTensor_sub_eq_principalSymbol_add_lowerOrder
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y =
      ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y +
        (chartRicciDiffFirstOrderRemainder (I := I) g₁ g₂ α i k y +
          (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y)) := by
  rw [chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₁ α i k y,
      chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₂ α i k y]
  have hsplit := chartRicciSecondOrderTerm_sub_eq_principalSymbol_add_remainder
    (I := I) g₁ g₂ α i k y
  rw [show chartRicciSecondOrderTerm (I := I) g₁ α i k y +
            chartRicciFirstOrderTerm (I := I) g₁ α i k y -
          (chartRicciSecondOrderTerm (I := I) g₂ α i k y +
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) =
        (chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            chartRicciSecondOrderTerm (I := I) g₂ α i k y) +
          (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) from by ring]
  rw [hsplit]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicci_pou_lip
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ : ℝ) (hQ₁_nn : 0 ≤ Q₁)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (Q₂ : ℝ) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a q)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ i k : Fin (Module.finrank ℝ E),
            |chartRicciTensor (I := I) (gSeq k₁) α i k (extChartAt I α b) -
              chartRicciTensor (I := I) (gSeq k₂) α i k (extChartAt I α b)| ≤
                C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
                  (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨Clip, hClip_pos, hClip⟩ :=
    christoffel_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁
  obtain ⟨Cdiff, hCdiff_pos, hCdiff⟩ :=
    christoffelD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁ Q₂ hQ₂_nn hQ₂
  obtain ⟨Mg, hMg_nn, hMg⟩ :=
    christoffel_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁
  let C : ℝ := 2 * (Module.finrank ℝ E : ℝ) * Cdiff +
    4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb i k
  have hjet2_nn : 0 ≤ DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hjet1_le_jet2 : DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)
  have hCdiff' : ∀ m i j k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) (gSeq k₁) α i j k) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (chartChristoffel (I := I) (gSeq k₂) α i j k) (extChartAt I α b)| ≤
        Cdiff * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    fun m i j k => hCdiff α hα k₁ k₂ b hb m i j k
  have hClip' : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₁) α i j k (extChartAt I α b) -
        chartChristoffel (I := I) (gSeq k₂) α i j k (extChartAt I α b)| ≤
        Clip * DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    fun i j k => hClip α hα k₁ k₂ b hb i j k
  have hMg1 : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₁) α i j k (extChartAt I α b)| ≤ Mg :=
    fun i j k => hMg α hα k₁ b hb i j k
  have hMg2 : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) (gSeq k₂) α i j k (extChartAt I α b)| ≤ Mg :=
    fun i j k => hMg α hα k₂ b hb i j k
  have h2nd := chartRicciSecondOrderTerm_sub_abs_le (I := I) (M := M)
    (gSeq k₁) (gSeq k₂) α hCdiff' i k
  have h1st := chartRicciFirstOrderTerm_sub_abs_le (I := I) (M := M)
    (gSeq k₁) (gSeq k₂) α hClip_pos.le hMg_nn hClip' hMg1 hMg2 i k
  have hsplit :
      chartRicciTensor (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciTensor (I := I) (gSeq k₂) α i k (extChartAt I α b) =
        (chartRicciSecondOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciSecondOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)) +
        (chartRicciFirstOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciFirstOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)) := by
    rw [chartRicciTensor_eq_secondOrder_add_firstOrder
        (I := I) (gSeq k₁) α i k (extChartAt I α b),
      chartRicciTensor_eq_secondOrder_add_firstOrder
        (I := I) (gSeq k₂) α i k (extChartAt I α b)]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  set jet2 : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
    (gSeq k₁) (gSeq k₂) α (extChartAt I α b) with hjet2_def
  have h1st' :
      |chartRicciFirstOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
        chartRicciFirstOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)| ≤
        4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 := by
    refine h1st.trans ?_
    refine mul_le_mul_of_nonneg_left hjet1_le_jet2 ?_
    positivity
  calc
    |chartRicciSecondOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciSecondOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)| +
        |chartRicciFirstOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciFirstOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)|
      ≤ 2 * (Module.finrank ℝ E : ℝ) * Cdiff * jet2 +
          4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 :=
        add_le_add h2nd h1st'
    _ ≤ C * jet2 := by
      dsimp [C]
      rw [add_mul, add_mul, one_mul]
      linarith

theorem exists_chartRicciTensor_lipschitz_on_compact
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i k : Fin (Module.finrank ℝ E),
      |chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y| ≤
        C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  obtain ⟨Clip, hClip_pos, hClip⟩ :=
    exists_chartChristoffel_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α hK hKsub
  have hCdiff_each : ∀ m : Fin (Module.finrank ℝ E),
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i j k : Fin (Module.finrank ℝ E),
        |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α i j k) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α i j k) y| ≤
          C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := fun m =>
    exists_chartChristoffelDeriv_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α m hK hKsub
  choose Cm hCm_pos hCm using hCdiff_each
  set Cdiff : ℝ := Finset.univ.sup' Finset.univ_nonempty Cm with hCdiff_def
  have hCdiff_nn : 0 ≤ Cdiff :=
    le_trans (hCm_pos (Classical.arbitrary _)).le
      (Finset.le_sup' Cm (Finset.mem_univ (Classical.arbitrary _)))
  obtain ⟨Mg1, hMg1_nn, hMg1⟩ := Parabolic.TensorSpectral.chartChristoffel_bdd_on_compact (I := I) g₁ α hK hKsub
  obtain ⟨Mg2, hMg2_nn, hMg2⟩ := Parabolic.TensorSpectral.chartChristoffel_bdd_on_compact (I := I) g₂ α hK hKsub
  set Mg : ℝ := max Mg1 Mg2 with hMg_def
  have hMg_nn : 0 ≤ Mg := le_max_of_le_left hMg1_nn
  refine ⟨2 * (Module.finrank ℝ E : ℝ) * Cdiff +
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg + 1, ?_, ?_⟩
  · have h1 : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) * Cdiff := by positivity
    have h2 : 0 ≤ 4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg := by
      have : 0 ≤ Clip := hClip_pos.le
      positivity
    linarith
  intro y hy i k
  have hjet2_nn : 0 ≤ DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hjet1_le_jet2 : DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y
  have hCdiff : ∀ m i j k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α i j k) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α i j k) y| ≤
        Cdiff * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
    intro m i' j' k'
    refine (hCm m y hy i' j' k').trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' Cm (Finset.mem_univ m)) hjet2_nn
  have hClip' : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) g₁ α i j k y -
          chartChristoffel (I := I) g₂ α i j k y| ≤
        Clip * DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
    fun i' j' k' => hClip y hy i' j' k'
  have hMg1' : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) g₁ α i j k y| ≤ Mg :=
    fun i' j' k' => (hMg1 y hy i' j' k').trans (le_max_left _ _)
  have hMg2' : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel (I := I) g₂ α i j k y| ≤ Mg :=
    fun i' j' k' => (hMg2 y hy i' j' k').trans (le_max_right _ _)
  have h2nd := chartRicciSecondOrderTerm_sub_abs_le (I := I) (M := M) g₁ g₂ α
    hCdiff i k
  have h1st := chartRicciFirstOrderTerm_sub_abs_le (I := I) (M := M) g₁ g₂ α
    hClip_pos.le hMg_nn hClip' hMg1' hMg2' i k
  have hsplit :
      chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y =
        (chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            chartRicciSecondOrderTerm (I := I) g₂ α i k y) +
          (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) := by
    rw [chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₁ α i k y,
        chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₂ α i k y]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  set jet2 : ℝ := DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hjet2_def
  have h1st' : |chartRicciFirstOrderTerm (I := I) g₁ α i k y -
        chartRicciFirstOrderTerm (I := I) g₂ α i k y| ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 := by
    refine h1st.trans ?_
    refine mul_le_mul_of_nonneg_left hjet1_le_jet2 ?_
    have : 0 ≤ Clip := hClip_pos.le
    positivity
  calc |chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            chartRicciSecondOrderTerm (I := I) g₂ α i k y| +
          |chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y|
      ≤ 2 * (Module.finrank ℝ E : ℝ) * Cdiff * jet2 +
          4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 := add_le_add h2nd h1st'
    _ ≤ (2 * (Module.finrank ℝ E : ℝ) * Cdiff +
          4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg + 1) * jet2 := by
        rw [add_mul, add_mul, one_mul]
        have : 0 ≤ jet2 := hjet2_nn
        linarith

end DeTurckCoefficients
end Spectral
end Analysis
end DifferentialGeometry

end
