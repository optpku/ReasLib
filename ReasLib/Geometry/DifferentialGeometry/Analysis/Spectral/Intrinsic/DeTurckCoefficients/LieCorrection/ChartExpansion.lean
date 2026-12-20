/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.Field
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
import ReasLib.Geometry.DifferentialGeometry.Tensor.Multilinear.Curry.Products

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
  (extChartAt_target_subset_interior_of_boundaryless)
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (unitModel ccTensor02Symm)
open DifferentialGeometry.PDE.DeTurck (deTurckVF)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private local instance instNormedAddCommGroupCLM1 :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instNormedSpaceCLM1 :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance instNormedAddCommGroupCLM2 :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instNormedSpaceCLM2 :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

section

open DifferentialGeometry.Geometry.Operator (chartInvGramMatrix)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (lieDeTurckChartSlope lieDeTurckChartSlope_eq_orderSplit)
open DifferentialGeometry.Analysis.Spectral.DeTurck (cometricLmodel)
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (deTurckLieSecondOrderPrincipalCoeff deTurckLieFirstOrderCoeff deTurckLieCoeffField
   deTurckLieSecondOrderPrincipalCoeff_apply_eq cometricFinBasisTrace_eq_chartInvGram_bilin
   quadrilinearMapSlotBilinearAt unitModel4SlotBilin_apply)

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieSecondOrder_operatorFieldApplication_value_invGram
    (g₀ g₁ : SmoothRiemannianMetric I M) (D : SmoothCcTensor g₀ 0 4)
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀ g₁) D) x
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j] =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix g₁ x x k₁ l *
          (unitModel (I := I) (M := M) g₀ 4 D x
              ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l,
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k₁]
            + unitModel (I := I) (M := M) g₀ 4 D x
              ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l,
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k₁]
            - unitModel (I := I) (M := M) g₀ 4 D x
              ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j,
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k₁]) := by
  classical
  refine (deTurckLieSecondOrderPrincipalCoeff_apply_eq (I := I) g₀ g₁ D x
    ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j]).trans ?_
  have hpack13 : ∀ (u w c v : E),
      quadrilinearMapSlotBilinearAt (E := E) (unitModel (I := I) (M := M) g₀ 4 D x)
        1 3 (by decide) ![u, 0, w, 0] c v =
      unitModel (I := I) (M := M) g₀ 4 D x ![u, c, w, v] := by
    intro u w c v
    rw [unitModel4SlotBilin_apply]
    refine congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 D x t) ?_
    funext m
    fin_cases m <;> simp [Function.update]
  have hpack23 : ∀ (u w c v : E),
      quadrilinearMapSlotBilinearAt (E := E) (unitModel (I := I) (M := M) g₀ 4 D x)
        2 3 (by decide) ![u, w, 0, 0] c v =
      unitModel (I := I) (M := M) g₀ 4 D x ![u, w, c, v] := by
    intro u w c v
    rw [unitModel4SlotBilin_apply]
    refine congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 D x t) ?_
    funext m
    fin_cases m <;> simp [Function.update]
  have hpat : ∀ (u w : E),
      (∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 D x
          ![u, cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            w, (Module.finBasis ℝ E) k]) =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix g₁ x x k₁ l *
          unitModel (I := I) (M := M) g₀ 4 D x
            ![u, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l, w, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k₁] := by
    intro u w
    rw [show (∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 D x
          ![u, cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            w, (Module.finBasis ℝ E) k]) =
      ∑ k : Fin (Module.finrank ℝ E),
        quadrilinearMapSlotBilinearAt (E := E) (unitModel (I := I) (M := M) g₀ 4 D x)
          1 3 (by decide) ![u, 0, w, 0]
          (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k) from
      Finset.sum_congr rfl (fun k _ => (hpack13 u w _ _).symm)]
    rw [cometricFinBasisTrace_eq_chartInvGram_bilin (I := I) g₁ x _]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [smul_eq_mul, hpack13 u w]
  have hpatH : (∑ k : Fin (Module.finrank ℝ E),
      unitModel (I := I) (M := M) g₀ 4 D x
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j,
          cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          (Module.finBasis ℝ E) k]) =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix g₁ x x k₁ l *
          unitModel (I := I) (M := M) g₀ 4 D x
            ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j,
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k₁] := by
    rw [show (∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 D x
          ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j,
            cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (Module.finBasis ℝ E) k]) =
      ∑ k : Fin (Module.finrank ℝ E),
        quadrilinearMapSlotBilinearAt (E := E) (unitModel (I := I) (M := M) g₀ 4 D x)
          2 3 (by decide)
          ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j, 0, 0]
          (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k) from
      Finset.sum_congr rfl (fun k _ =>
        (hpack23 ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) _ _).symm)]
    rw [cometricFinBasisTrace_eq_chartInvGram_bilin (I := I) g₁ x _]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [smul_eq_mul, hpack23 ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hpat ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j),
    hpat ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i), hpatH]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k₁ _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

open DifferentialGeometry.PDE.DeTurck.RicciLinearization (realizedGramDeriv)
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (secondOrderCovariantDerivativeCorrection firstOrderCovariantDerivativeCorrection
   partialDeriv2_realizedGramDeriv_eq_half_sum_euclidPartial2
   euclidPartial_swap_chartPushedRaw_tensorChartComponentRaw)
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
  (chartDeTurckCorrectionPrincipalSymbolExprRaw chartDeTurckCorrectionHessBlockRaw)
open DifferentialGeometry.Geometry.Operator (chartGramOnE chartInvGramOnE)

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_partialDeriv2_realizedGramDeriv_swap
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (m₁ m₂ a b : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m₂
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m₁
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b))
        (extChartAt I x x) =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m₁
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m₂
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b))
        (extChartAt I x x) := by
  rw [partialDeriv2_realizedGramDeriv_eq_half_sum_euclidPartial2 (I := I) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' x m₁ m₂ a b,
    partialDeriv2_realizedGramDeriv_eq_half_sum_euclidPartial2 (I := I) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' x m₂ m₁ a b]
  rw [euclidPartial_swap_chartPushedRaw_tensorChartComponentRaw (I := I) g₀ (T - T') x m₂ m₁ a b,
    euclidPartial_swap_chartPushedRaw_tensorChartComponentRaw (I := I) g₀ (T - T') x m₂ m₁ b a]

open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.Geometry.Operator (chartGramOnE chartInvGramOnE)

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_P2_halfCollapse
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g₁ : SmoothRiemannianMetric I M) (x : M) (d e : Fin (Module.finrank ℝ E)) :
    (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ x k e (extChartAt I x x) *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₁ x a b (extChartAt I x x) *
              chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) d a b k
                (extChartAt I x x)) =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ l *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x e k₁))
              (extChartAt I x x)
            - (1 / 2 : ℝ) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
                  (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l k₁))
                (extChartAt I x x)) := by
  classical
  set pd2 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun d' a' l' b' =>
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d'
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a'
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l' b'))
      (extChartAt I x x) with hpd2
  set CIM : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun a b =>
    chartInvGramMatrix (I := I) g₁ x x a b with hCIM
  set CGM : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun a b =>
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ x x a b with hCGM
  have hHB : ∀ k a b : Fin (Module.finrank ℝ E),
      chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) d a b k
          (extChartAt I x x) =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          CIM k l * (pd2 d a l b + pd2 d b l a - pd2 d l a b) := by
    intro k a b
    rw [chartDeTurckCorrectionHessBlockRaw]
    refine congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) ?_
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramOnE_extChartAt_self (I := I) g₁ x k l]
  have hstep1 : (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g₁ x k e (extChartAt I x x) *
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₁ x a b (extChartAt I x x) *
            chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
              (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) d a b k
              (extChartAt I x x)) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), ∑ l : Fin
        (Module.finrank ℝ E),
        CIM a b * ((1 / 2 : ℝ) *
          ((∑ k : Fin (Module.finrank ℝ E), CGM k e * CIM k l) *
            (pd2 d a l b + pd2 d b l a - pd2 d l a b))) := by
    rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ x k e (extChartAt I x x) *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₁ x a b (extChartAt I x x) *
              chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) d a b k
                (extChartAt I x x)) =
      ∑ k : Fin (Module.finrank ℝ E),
        CGM k e * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          CIM a b * ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            CIM k l * (pd2 d a l b + pd2 d b l a - pd2 d l a b)) from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [DifferentialGeometry.PDE.DeTurck.DeTurckLinearization.chartGramOnE_extChartAt_self (I := I) g₁ x k e]
      refine congrArg (fun t : ℝ => CGM k e * t) ?_
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramOnE_extChartAt_self (I := I) g₁ x a b, hHB k a b]]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  rw [hstep1]
  have hstep2 : ∀ a b : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        CIM a b * ((1 / 2 : ℝ) *
          ((∑ k : Fin (Module.finrank ℝ E), CGM k e * CIM k l) *
            (pd2 d a l b + pd2 d b l a - pd2 d l a b)))) =
      CIM a b * ((1 / 2 : ℝ) * (pd2 d a e b + pd2 d b e a - pd2 d e a b)) := by
    intro a b
    rw [Finset.sum_congr rfl (fun l _ => by
        rw [DifferentialGeometry.PDE.DeTurck.DeTurckLinearization.sum_chartGram_mul_chartInvGram_self (I := I) g₁ x e l] :
      ∀ l ∈ Finset.univ,
        CIM a b * ((1 / 2 : ℝ) *
          ((∑ k : Fin (Module.finrank ℝ E), CGM k e * CIM k l) *
            (pd2 d a l b + pd2 d b l a - pd2 d l a b))) =
        CIM a b * ((1 / 2 : ℝ) *
          ((if l = e then (1 : ℝ) else 0) *
            (pd2 d a l b + pd2 d b l a - pd2 d l a b))))]
    rw [Finset.sum_eq_single e]
    · rw [ite_eq_left rfl, one_mul]
    · intro l _ hl
      rw [ite_eq_right hl, zero_mul, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ e) h
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hstep2 a b))]
  have hterm1 : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      CIM a b * ((1 / 2 : ℝ) * pd2 d a e b)) =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        CIM k₁ l * ((1 / 2 : ℝ) * pd2 d l e k₁) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [show CIM l k₁ = CIM k₁ l from DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramMatrix_self_symm (I := I) g₁ x l k₁]
  have hterm3 : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      CIM a b * ((1 / 2 : ℝ) * pd2 d e a b)) =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        CIM k₁ l * ((1 / 2 : ℝ) * pd2 d e l k₁) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [show CIM l k₁ = CIM k₁ l from DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramMatrix_self_symm (I := I) g₁ x l k₁]
  have hsplit : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      CIM a b * ((1 / 2 : ℝ) * (pd2 d a e b + pd2 d b e a - pd2 d e a b))) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        CIM a b * ((1 / 2 : ℝ) * pd2 d a e b))
      + (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        CIM a b * ((1 / 2 : ℝ) * pd2 d b e a))
      - (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        CIM a b * ((1 / 2 : ℝ) * pd2 d e a b)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [hsplit, hterm1, hterm3]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k₁ _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (deTurckLieSecondOrderPrincipalCoeff cometricFinBasisTrace_eq_chartInvGram_bilin)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem lieTerm_secondOrder_value_eq_principal_add_tail
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g₁ : SmoothRiemannianMetric I M) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀ g₁)
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j] =
      chartDeTurckCorrectionPrincipalSymbolExprRaw (I := I) g₁ x
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j (extChartAt I x x)
        + ∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g₁ x x k₁ l *
              (secondOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
                  (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![i, l, j, k₁]
                + secondOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
                  (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![j, l, i, k₁]
                - secondOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
                  (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![i, j, l, k₁]) := by
  classical
  set pd2 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun d' a' l' b' =>
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d'
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a'
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l' b'))
      (extChartAt I x x) with hpd2
  set R4 : (Fin 4 → Fin (Module.finrank ℝ E)) → ℝ := fun Jdx =>
    secondOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
      (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x Jdx with hR4
  set CIM : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun a b =>
    chartInvGramMatrix (I := I) g₁ x x a b with hCIM
  rw [lieSecondOrder_operatorFieldApplication_value_invGram (I := I) g₀ g₁
    (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x i j]
  have hU4 : ∀ a b c d : Fin (Module.finrank ℝ E),
      unitModel (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E b, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E c, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E d] =
        pd2 a b c d + R4 ![a, b, c, d] := fun a b c d =>
    lieSecondOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b c d
  rw [Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ => by
      rw [hU4 i l j k₁, hU4 j l i k₁, hU4 i j l k₁] :
    ∀ l ∈ Finset.univ,
      chartInvGramMatrix (I := I) g₁ x x k₁ l *
        (unitModel (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
            ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]
          + unitModel (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
            ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]
          - unitModel (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
            ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])
              =
      CIM k₁ l *
        ((pd2 i l j k₁ + R4 ![i, l, j, k₁])
          + (pd2 j l i k₁ + R4 ![j, l, i, k₁])
          - (pd2 i j l k₁ + R4 ![i, j, l, k₁]))))]
  have hsplit : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
      CIM k₁ l *
        ((pd2 i l j k₁ + R4 ![i, l, j, k₁])
          + (pd2 j l i k₁ + R4 ![j, l, i, k₁])
          - (pd2 i j l k₁ + R4 ![i, j, l, k₁]))) =
      (∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        CIM k₁ l * (pd2 i l j k₁ + pd2 j l i k₁ - pd2 i j l k₁))
      + (∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        CIM k₁ l * (R4 ![i, l, j, k₁] + R4 ![j, l, i, k₁] - R4 ![i, j, l, k₁])) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hsplit]
  refine congrArg (fun t : ℝ => t + _) ?_
  rw [show chartDeTurckCorrectionPrincipalSymbolExprRaw (I := I) g₁ x
      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j (extChartAt I x x) =
    (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ x k j (extChartAt I x x) *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₁ x a b (extChartAt I x x) *
              chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i a b k
                (extChartAt I x x)) +
    (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ x i k (extChartAt I x x) *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₁ x a b (extChartAt I x x) *
              chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) j a b k
                (extChartAt I x x)) from rfl]
  rw [Finset.sum_congr rfl (fun k _ => by
      rw [DifferentialGeometry.Geometry.Operator.chartGramOnE_symm (I := I) g₁ x i k
        (extChartAt I x x)] :
    ∀ k ∈ Finset.univ,
      chartGramOnE (I := I) g₁ x i k (extChartAt I x x) *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₁ x a b (extChartAt I x x) *
              chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) j a b k
                (extChartAt I x x) =
      chartGramOnE (I := I) g₁ x k i (extChartAt I x x) *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₁ x a b (extChartAt I x x) *
              chartDeTurckCorrectionHessBlockRaw (I := I) g₁ x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) j a b k
                (extChartAt I x x))]
  rw [lieTerm_P2_halfCollapse (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g₁ x i j,
    lieTerm_P2_halfCollapse (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g₁ x j i]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k₁ _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [hpd2]
  rw [lieTerm_partialDeriv2_realizedGramDeriv_swap (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' x i j l k₁]
  ring

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_cometric_doubleTrace_eq_invGram
    (g₁ : SmoothRiemannianMetric I M) (x : M)
    (F : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        F (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis l)))
          ((Module.finBasis ℝ E) l)
          (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k)) =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        ∑ l₁ : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g₁ x x k₁ p *
            (chartInvGramMatrix (I := I) g₁ x x l₁ m *
              F (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)) := by
  classical
  have hinner : ∀ c v : E,
      (∑ l : Fin (Module.finrank ℝ E),
        F (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis l)))
          ((Module.finBasis ℝ E) l) c v) =
      (∑ l : Fin (Module.finrank ℝ E),
        (F (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis l)))
          ((Module.finBasis ℝ E) l) : E →L[ℝ] E →L[ℝ] ℝ)) c v := by
    intro c v
    rw [sum_apply, sum_apply]
  rw [show (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
      F (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis l)))
        ((Module.finBasis ℝ E) l)
        (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        ((Module.finBasis ℝ E) k)) =
    ∑ k : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        (F (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis l)))
          ((Module.finBasis ℝ E) l) : E →L[ℝ] E →L[ℝ] ℝ))
        (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        ((Module.finBasis ℝ E) k) from
    Finset.sum_congr rfl (fun k _ => (hinner _ _))]
  rw [cometricFinBasisTrace_eq_chartInvGram_bilin (I := I) g₁ x _]
  refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => ?_))
  rw [smul_eq_mul]
  rw [show (∑ l₁ : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g₁ x x k₁ p *
        (chartInvGramMatrix (I := I) g₁ x x l₁ m *
          F (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))) =
    chartInvGramMatrix (I := I) g₁ x x k₁ p *
      ∑ l₁ : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x l₁ m *
          F (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l₁ _ => ?_)
    rw [Finset.mul_sum]]
  refine congrArg (fun t : ℝ => chartInvGramMatrix (I := I) g₁ x x k₁ p * t) ?_
  rw [sum_apply, sum_apply]
  rw [show (∑ l : Fin (Module.finrank ℝ E),
      F (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis l)))
        ((Module.finBasis ℝ E) l) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)) =
    ∑ l : Fin (Module.finrank ℝ E),
      ContinuousLinearMap.evalCurriedFourLastTwo F
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)
        (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis l)))
        ((Module.finBasis ℝ E) l) from
    Finset.sum_congr rfl (fun l _ => rfl)]
  rw [cometricFinBasisTrace_eq_chartInvGram_bilin (I := I) g₁ x _]
  refine Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))
  rw [smul_eq_mul]
  rfl

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (unitModel3SlotBilin metricConnectionDifferenceLoweredTrilin deTurckLieFirstOrderCoeff
   deTurckLieFirstOrderCoeff_apply_eq)

omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_unitModel3SlotBilin_apply
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (i j : Fin 3) (hij : i ≠ j) (base : Fin 3 → E) (c v : E) :
    unitModel3SlotBilin (E := E) f i j hij base c v =
      f (Function.update (Function.update base i c) j v) := rfl

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_doubleTrace_slotBilin
    (g₁ : SmoothRiemannianMetric I M) (x : M)
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (i₁ i₂ : Fin 3) (h12 : i₁ ≠ i₂) (base : Fin 3 → E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        unitModel3SlotBilin (E := E) W3 i₁ i₂ h12 base
            (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)))
            (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))) *
          B ((Module.finBasis ℝ E) l) ((Module.finBasis ℝ E) k)) =
      ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        ∑ l₁ : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g₁ x x k₁ p *
            (chartInvGramMatrix (I := I) g₁ x x l₁ m *
              (unitModel3SlotBilin (E := E) W3 i₁ i₂ h12 base
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) *
                B (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))) := by
  classical
  have hbrick := lieTerm_cometric_doubleTrace_eq_invGram (I := I) g₁ x
    (ContinuousLinearMap.curriedBilinearMul
      (unitModel3SlotBilin (E := E) W3 i₁ i₂ h12 base) B)
  rw [show (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
      unitModel3SlotBilin (E := E) W3 i₁ i₂ h12 base
          (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis l)))
          (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k))) *
        B ((Module.finBasis ℝ E) l) ((Module.finBasis ℝ E) k)) =
    ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
      ContinuousLinearMap.curriedBilinearMul
        (unitModel3SlotBilin (E := E) W3 i₁ i₂ h12 base) B
        (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis l)))
        ((Module.finBasis ℝ E) l)
        (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        ((Module.finBasis ℝ E) k) from
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))]
  · rw [hbrick]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
      Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
    rw [ContinuousLinearMap.curriedBilinearMul_apply]
  · rw [ContinuousLinearMap.curriedBilinearMul_apply]

omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_slot12_pack
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (w c v : E) :
    unitModel3SlotBilin (E := E) W3 1 2 (by decide) ![w, 0, 0] c v = W3 ![w, c, v] := by
  rw [lieTerm_unitModel3SlotBilin_apply]
  refine congrArg (fun t : Fin 3 → E => W3 t) ?_
  funext j
  fin_cases j <;> simp [Function.update]

omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_slot02_pack
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (w c v : E) :
    unitModel3SlotBilin (E := E) W3 0 2 (by decide) ![0, w, 0] c v = W3 ![c, w, v] := by
  rw [lieTerm_unitModel3SlotBilin_apply]
  refine congrArg (fun t : Fin 3 → E => W3 t) ?_
  funext j
  fin_cases j <;> simp [Function.update]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_firstOrder_group_traced
    (g₀X g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (v0 v1 : E) :
    ((∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![v0,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v1 ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k))
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![v0,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x ((Module.finBasis ℝ E) l)
              ((Module.finBasis ℝ E) k)) v1)
      - W3 ![v0, v1,
          (show E from
            (PDE.DeTurck.deTurckVF (I := I) g₁ g₀X : Π y : M, TangentSpace I y) x)]
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              v1,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 ((Module.finBasis ℝ E) k))
            ((Module.finBasis ℝ E) l))
      - (∑ k : Fin (Module.finrank ℝ E),
        W3 ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
              (show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1),
              ((Module.finBasis ℝ E) k)])
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              v1,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k))) =
    ((∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![v0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v1 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![v0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)) v1)))
      - W3 ![v0, v1,
          (show E from
            (PDE.DeTurck.deTurckVF (I := I) g₁ g₀X : Π y : M, TangentSpace I y) x)]
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, v1, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p,
                (show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1),
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, v1, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))))) := by
  classical
  have hT2 : (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![v0,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v1 ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k)) =
      (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![v0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v1 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)))) := by
    have h := lieTerm_doubleTrace_slotBilin (I := I) g₁ x W3 1 2 (by decide)
      ![v0, 0, 0] ((metricConnectionDifferenceLoweredTrilin (I := I) g₁ g₁ g₀X x) v1)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [lieTerm_slot12_pack]
      rfl
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      rw [lieTerm_slot12_pack]
      rfl
  have hT3 : (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![v0,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x ((Module.finBasis ℝ E) l)
              ((Module.finBasis ℝ E) k)) v1) =
      (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![v0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)) v1))) := by
    have h := lieTerm_doubleTrace_slotBilin (I := I) g₁ x W3 1 2 (by decide)
      ![v0, 0, 0] (ContinuousLinearMap.evalCurriedThreeLast
        (metricConnectionDifferenceLoweredTrilin (I := I) g₁ g₁ g_bg x) v1)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [lieTerm_slot12_pack]
      rfl
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      rw [lieTerm_slot12_pack]
      rfl
  have hT5 : (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              v1,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 ((Module.finBasis ℝ E) k))
            ((Module.finBasis ℝ E) l)) =
      (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, v1, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)))) := by
    have h := lieTerm_doubleTrace_slotBilin (I := I) g₁ x W3 0 2 (by decide)
      ![0, v1, 0] (((metricConnectionDifferenceLoweredTrilin (I := I) g₁ g₁ g₀X x) v0).flip)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [lieTerm_slot02_pack]
      rfl
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      rw [lieTerm_slot02_pack]
      rfl
  have hT7 : (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        W3 ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)),
              v1,
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k)) =
      (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, v1, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)))) := by
    have h := lieTerm_doubleTrace_slotBilin (I := I) g₁ x W3 0 2 (by decide)
      ![0, v1, 0] ((metricConnectionDifferenceLoweredTrilin (I := I) g₁ g₁ g₀X x) v0)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [lieTerm_slot02_pack]
      rfl
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      rw [lieTerm_slot02_pack]
      rfl
  have hT6 : (∑ k : Fin (Module.finrank ℝ E),
        W3 ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
              (show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1),
              ((Module.finBasis ℝ E) k)]) =
      (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p,
                (show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1),
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]) := by
    have h := cometricFinBasisTrace_eq_chartInvGram_bilin (I := I) g₁ x
      (unitModel3SlotBilin (E := E) W3 0 2 (by decide)
        ![0, (show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1), 0])
    refine Eq.trans ?_ (Eq.trans h ?_)
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [lieTerm_slot02_pack]
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => ?_))
      rw [smul_eq_mul, lieTerm_slot02_pack]
  rw [hT2, hT3, hT5, hT7, hT6]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_firstOrder_T14_traced
    (g₀X g₁ : SmoothRiemannianMetric I M) (x : M)
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (v0 v1 : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        W3 ![(show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1),
              cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
              ((Module.finBasis ℝ E) k)]) =
      (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          W3 ![(show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1),
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p,
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]) := by
  classical
  have h := cometricFinBasisTrace_eq_chartInvGram_bilin (I := I) g₁ x
    (unitModel3SlotBilin (E := E) W3 1 2 (by decide)
      ![(show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀X x v0 v1), 0, 0])
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [lieTerm_slot12_pack]
  · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => ?_))
    rw [smul_eq_mul, lieTerm_slot12_pack]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieTerm_firstOrder_value_traced
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (D : SmoothCcTensor g₀ 0 3)
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 3 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg) D) x
        ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j] =
      unitModel (I := I) (M := M) g₀ 3 D x
        ![(show E from
            (PDE.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x),
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j]
      + ((∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))))
      - unitModel (I := I) (M := M) g₀ 3 D x ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j),
          (show E from
            (PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)]
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          unitModel (I := I) (M := M) g₀ 3 D x ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p,
                (show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)),
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)))))
      + ((∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g_bg x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁)
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i))))
      - unitModel (I := I) (M := M) g₀ 3 D x ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i),
          (show E from
            (PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)]
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          unitModel (I := I) (M := M) g₀ 3 D x ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p,
                (show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)),
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          (chartInvGramMatrix (I := I) g₁ x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3 D x
              ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              g₁.inner x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l₁))
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁)))))
      + (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k₁ p *
          unitModel (I := I) (M := M) g₀ 3 D x
            ![(show E from PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)),
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p,
                DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]) := by
  classical
  refine (deTurckLieFirstOrderCoeff_apply_eq (I := I) g₀ g₁ g_bg D x
    ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j]).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
  · exact lieTerm_firstOrder_group_traced (I := I) g₀ g₁ g_bg x
      (unitModel (I := I) (M := M) g₀ 3 D x) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)
  · exact lieTerm_firstOrder_group_traced (I := I) g₀ g₁ g_bg x
      (unitModel (I := I) (M := M) g₀ 3 D x) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
  · exact lieTerm_firstOrder_T14_traced (I := I) g₀ g₁ x
      (unitModel (I := I) (M := M) g₀ 3 D x) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_bilin_expand_fst (F : E →L[ℝ] E →L[ℝ] ℝ)
    (c : Fin (Module.finrank ℝ E) → ℝ) (w : Fin (Module.finrank ℝ E) → E) (v : E) :
    F (∑ q : Fin (Module.finrank ℝ E), c q • w q) v =
      ∑ q : Fin (Module.finrank ℝ E), c q * F (w q) v := by
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_bilin_expand_snd (F : E →L[ℝ] E →L[ℝ] ℝ) (u : E)
    (c : Fin (Module.finrank ℝ E) → ℝ) (w : Fin (Module.finrank ℝ E) → E) :
    F u (∑ q : Fin (Module.finrank ℝ E), c q • w q) =
      ∑ q : Fin (Module.finrank ℝ E), c q * F u (w q) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_U3_sum_slot0
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (c : Fin (Module.finrank ℝ E) → ℝ) (u v : E) :
    W3 ![∑ q : Fin (Module.finrank ℝ E), c q • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, u, v] =
      ∑ q : Fin (Module.finrank ℝ E), c q * W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, u, v] := by
  refine ((lieTerm_slot02_pack (E := E) W3 u
    (∑ q : Fin (Module.finrank ℝ E), c q • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q) v).symm).trans ?_
  refine (lieTerm_bilin_expand_fst (E := E)
    (unitModel3SlotBilin (E := E) W3 0 2 (by decide) ![0, u, 0]) c
    (fun q => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q) v).trans ?_
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact congrArg (HMul.hMul (c q)) (lieTerm_slot02_pack (E := E) W3 u (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q) v)

omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_U3_sum_slot1
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (u : E) (c : Fin (Module.finrank ℝ E) → ℝ) (v : E) :
    W3 ![u, ∑ q : Fin (Module.finrank ℝ E), c q • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, v] =
      ∑ q : Fin (Module.finrank ℝ E), c q * W3 ![u, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, v] := by
  refine ((lieTerm_slot12_pack (E := E) W3 u
    (∑ q : Fin (Module.finrank ℝ E), c q • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q) v).symm).trans ?_
  refine (lieTerm_bilin_expand_fst (E := E)
    (unitModel3SlotBilin (E := E) W3 1 2 (by decide) ![u, 0, 0]) c
    (fun q => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q) v).trans ?_
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact congrArg (HMul.hMul (c q)) (lieTerm_slot12_pack (E := E) W3 u (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q) v)

omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_U3_sum_slot2
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (u v : E) (c : Fin (Module.finrank ℝ E) → ℝ) :
    W3 ![u, v, ∑ q : Fin (Module.finrank ℝ E), c q • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q] =
      ∑ q : Fin (Module.finrank ℝ E), c q * W3 ![u, v, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q] := by
  refine ((lieTerm_slot12_pack (E := E) W3 u v
    (∑ q : Fin (Module.finrank ℝ E), c q • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q)).symm).trans ?_
  refine (lieTerm_bilin_expand_snd (E := E)
    (unitModel3SlotBilin (E := E) W3 1 2 (by decide) ![u, 0, 0]) v c
    (fun q => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q)).trans ?_
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact congrArg (HMul.hMul (c q)) (lieTerm_slot12_pack (E := E) W3 u v (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_inner_connectionDifference_chartBasis_value
    (gm gA gB : SmoothRiemannianMetric I M) (x : M)
    (a c d : Fin (Module.finrank ℝ E)) :
    gm.inner x
        (PDE.DeTurck.connectionDifference (I := I) gA gB x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E c))
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E d) =
      ∑ q : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
            (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
            (extChartAt I x x)) *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) gm x x q d := by
  have hconn := DifferentialGeometry.PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum_self gA gB x a c
  simp only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply] at hconn
  refine (congrArg (fun t : TangentSpace I x => gm.inner x t (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E d))
    hconn).trans ?_
  refine (lieTerm_bilin_expand_fst (E := E) (gm.inner x)
    (fun q => DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
        (extChartAt I x x) -
      DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
        (extChartAt I x x))
    (fun q => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E d)).trans ?_
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact congrArg (HMul.hMul _) (by
    simpa only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply] using!
      DifferentialGeometry.Tensor.Coordinates.inner_centeredChartTangentBasis gm x q d)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_U3_deTurckVF_slot0_value
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (gA gB : SmoothRiemannianMetric I M) (x : M) (u v : E) :
    W3 ![(show E from
        (PDE.DeTurck.deTurckVF (I := I) gA gB : Π y : M, TangentSpace I y) x), u, v] =
      ∑ w : Fin (Module.finrank ℝ E),
        PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I) gA gB x w
            (extChartAt I x x) *
          W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w, u, v] := by
  have hW : (show E from
      (PDE.DeTurck.deTurckVF (I := I) gA gB : Π y : M, TangentSpace I y) x) =
      ∑ w : Fin (Module.finrank ℝ E),
        PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I) gA gB x w
            (extChartAt I x x) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w :=
    by
      have h := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        (PDE.DeTurck.deTurckVF_apply_eq_chartDeTurckVFComp_sum_self (I := I) gA gB x)
      rw [map_sum] at h
      simp_rw [map_smul, DifferentialGeometry.Tensor.Coordinates.tangent_model_equiv_centered_chart_basis] at h
      rw [tangentSpaceModelContinuousLinearEquiv_apply] at h
      exact h
  refine (congrArg (fun t : E => W3 ![t, u, v]) hW).trans ?_
  exact lieTerm_U3_sum_slot0 (E := E) W3
    (fun w => PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I) gA gB x w
      (extChartAt I x x)) u v

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_U3_deTurckVF_slot2_value
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (gA gB : SmoothRiemannianMetric I M) (x : M) (u v : E) :
    W3 ![u, v, (show E from
        (PDE.DeTurck.deTurckVF (I := I) gA gB : Π y : M, TangentSpace I y) x)] =
      ∑ w : Fin (Module.finrank ℝ E),
        PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I) gA gB x w
            (extChartAt I x x) *
          W3 ![u, v, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w] := by
  have hW : (show E from
      (PDE.DeTurck.deTurckVF (I := I) gA gB : Π y : M, TangentSpace I y) x) =
      ∑ w : Fin (Module.finrank ℝ E),
        PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I) gA gB x w
            (extChartAt I x x) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w :=
    by
      have h := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        (PDE.DeTurck.deTurckVF_apply_eq_chartDeTurckVFComp_sum_self (I := I) gA gB x)
      rw [map_sum] at h
      simp_rw [map_smul, DifferentialGeometry.Tensor.Coordinates.tangent_model_equiv_centered_chart_basis] at h
      rw [tangentSpaceModelContinuousLinearEquiv_apply] at h
      exact h
  refine (congrArg (fun t : E => W3 ![u, v, t]) hW).trans ?_
  exact lieTerm_U3_sum_slot2 (E := E) W3 u v
    (fun w => PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I) gA gB x w
      (extChartAt I x x))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_U3_connectionDifference_slot0_value
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (gA gB : SmoothRiemannianMetric I M) (x : M)
    (a c : Fin (Module.finrank ℝ E)) (u v : E) :
    W3 ![(show E from PDE.DeTurck.connectionDifference (I := I) gA gB x
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E c)), u, v] =
      ∑ q : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
            (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
            (extChartAt I x x)) *
          W3 ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, u, v] := by
  have hconn : (show E from PDE.DeTurck.connectionDifference (I := I) gA gB x
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E c)) =
      ∑ q : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
            (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
            (extChartAt I x x)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q :=
    by simpa only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply] using!
      DifferentialGeometry.PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum_self gA gB x a c
  refine (congrArg (fun t : E => W3 ![t, u, v]) hconn).trans ?_
  exact lieTerm_U3_sum_slot0 (E := E) W3
    (fun q => DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
        (extChartAt I x x) -
      DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
        (extChartAt I x x)) u v

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_U3_connectionDifference_slot1_value
    (W3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (gA gB : SmoothRiemannianMetric I M) (x : M)
    (a c : Fin (Module.finrank ℝ E)) (u v : E) :
    W3 ![u, (show E from PDE.DeTurck.connectionDifference (I := I) gA gB x
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E c)), v] =
      ∑ q : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
            (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
            (extChartAt I x x)) *
          W3 ![u, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, v] := by
  have hconn : (show E from PDE.DeTurck.connectionDifference (I := I) gA gB x
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E c)) =
      ∑ q : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
            (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
            (extChartAt I x x)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q :=
    by simpa only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply] using!
      DifferentialGeometry.PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum_self gA gB x a c
  refine (congrArg (fun t : E => W3 ![u, t, v]) hconn).trans ?_
  exact lieTerm_U3_sum_slot1 (E := E) W3 u
    (fun q => DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x c a q
        (extChartAt I x x) -
      DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x c a q
        (extChartAt I x x)) v

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_firstOrder_value_realized
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (_hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (_hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 3 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
        ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j] =
      (∑ w : Fin (Module.finrank ℝ E),
        PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) *
          unitModel (I := I) (M := M) g₀ 3
            (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
            ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j])
      + ((∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g₀ x l₁ j q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g_bg x k₁ l₁ q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j))))
      - (∑ w : Fin (Module.finrank ℝ E),
        PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w (extChartAt I x x) *
          unitModel (I := I) (M := M) g₀ 3
            (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
            ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w])
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g₀ x k₁ i q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                g₀ x j i q (extChartAt I x x)) *
              unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g₀ x l₁ i q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))))
      + ((∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g₀ x l₁ i q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g_bg x k₁ l₁ q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i))))
      - (∑ w : Fin (Module.finrank ℝ E),
        PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w (extChartAt I x x) *
          unitModel (I := I) (M := M) g₀ 3
            (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
            ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w])
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g₀ x k₁ j q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁))))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                g₀ x i j q (extChartAt I x x)) *
              unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]))
      - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i), DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
              (∑ q : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
                  DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                    g₀ x l₁ j q (extChartAt I x x)) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))))
      + (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
                g₀ x j i q (extChartAt I x x)) *
              unitModel (I := I) (M := M) g₀ 3
                (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
                ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])) := by
  classical
  refine (lieTerm_firstOrder_value_traced (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
    (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x i j).trans
      ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact lieTerm_U3_deTurckVF_slot0_value (I := I)
      (unitModel (I := I) (M := M) g₀ 3
        (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)
  · refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) ?_ ?_) ?_) ?_) ?_) ?_
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x j l₁ k₁)))
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x l₁ k₁ j)))
    · exact lieTerm_U3_deTurckVF_slot2_value (I := I)
        (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x i k₁ l₁)))
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => ?_))
      exact congrArg (HMul.hMul _)
        (lieTerm_U3_connectionDifference_slot1_value (I := I)
          (unitModel (I := I) (M := M) g₀ 3
            (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x i j
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x i l₁ k₁)))
  · refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) ?_ ?_) ?_) ?_) ?_) ?_
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x i l₁ k₁)))
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x l₁ k₁ i)))
    · exact lieTerm_U3_deTurckVF_slot2_value (I := I)
        (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x j k₁ l₁)))
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => ?_))
      exact congrArg (HMul.hMul _)
        (lieTerm_U3_connectionDifference_slot1_value (I := I)
          (unitModel (I := I) (M := M) g₀ 3
            (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x j i
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
      exact congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
        (lieTerm_inner_connectionDifference_chartBasis_value (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x j l₁ k₁)))
  · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => ?_))
    exact congrArg (HMul.hMul _)
      (lieTerm_U3_connectionDifference_slot0_value (I := I)
        (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x i j
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁))

namespace O1Abstract

variable {n : ℕ}

private lemma o1_sum_ite (g : Fin n → ℝ) (p : Fin n) :
    (∑ q : Fin n, g q * (if p = q then (1 : ℝ) else 0)) = g p := by
  simp [mul_ite]

private lemma o1_sink4 (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n, ∑ q : Fin n, F k₁ p l₁ m q)
    = ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n, ∑ q : Fin n, ∑ k₁ : Fin n, F k₁ p l₁ m q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm]

private lemma o1_sink4mid (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n, ∑ q : Fin n, F k₁ p l₁ m q)
    = ∑ k₁ : Fin n, ∑ p : Fin n, ∑ m : Fin n, ∑ q : Fin n, ∑ l₁ : Fin n, F k₁ p l₁ m q := by
  refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm]

section Collapses

variable (ig cg : Fin n → Fin n → ℝ)

private lemma o1_col2
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a) (p q : Fin n) :
    (∑ k : Fin n, ig k p * cg q k) = if p = q then (1 : ℝ) else 0 := by
  rw [show (∑ k : Fin n, ig k p * cg q k) = ∑ k : Fin n, cg k q * ig k p from
    Finset.sum_congr rfl (fun k _ => by rw [hcgs q k]; ring)]
  exact hcol p q

private lemma o1_col3
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (higs : ∀ a b : Fin n, ig a b = ig b a) (q c : Fin n) :
    (∑ l : Fin n, ig q l * cg l c) = if q = c then (1 : ℝ) else 0 := by
  rw [show (∑ l : Fin n, ig q l * cg l c) = ∑ l : Fin n, cg l c * ig l q from
    Finset.sum_congr rfl (fun l _ => by rw [higs q l]; ring)]
  exact hcol q c

private lemma o1_col4
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a) (l m : Fin n) :
    (∑ c : Fin n, cg l c * ig c m) = if m = l then (1 : ℝ) else 0 := by
  rw [show (∑ c : Fin n, cg l c * ig c m) = ∑ c : Fin n, cg c l * ig c m from
    Finset.sum_congr rfl (fun c _ => by rw [hcgs l c])]
  exact hcol m l

end Collapses

section QuadCollapse

variable (ig cg : Fin n → Fin n → ℝ) (g1 g0 : Fin n → Fin n → Fin n → ℝ)
    (X : Fin n → Fin n → ℝ)

private lemma o1_quadAC
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a) (v : Fin n) :
    (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
      ig k₁ p * (ig l₁ m * (X m p * (∑ q : Fin n, (g1 l₁ v q - g0 l₁ v q) * cg q k₁))))
    = (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a v c * X b c))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a v c * X b c)) := by
  have hpt : ∀ k₁ p l₁ m : Fin n,
      ig k₁ p * (ig l₁ m * (X m p * (∑ q : Fin n, (g1 l₁ v q - g0 l₁ v q) * cg q k₁)))
      = ∑ q : Fin n,
          (ig l₁ m * ((g1 l₁ v q - g0 l₁ v q) * X m p)) * (ig k₁ p * cg q k₁) := by
    intro k₁ p l₁ m
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  rw [Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
    Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => hpt k₁ p l₁ m))))]
  rw [o1_sink4 (fun k₁ p l₁ m q =>
    (ig l₁ m * ((g1 l₁ v q - g0 l₁ v q) * X m p)) * (ig k₁ p * cg q k₁))]
  have hcolpt : ∀ p l₁ m q : Fin n,
      (∑ k₁ : Fin n,
        (ig l₁ m * ((g1 l₁ v q - g0 l₁ v q) * X m p)) * (ig k₁ p * cg q k₁))
      = (ig l₁ m * ((g1 l₁ v q - g0 l₁ v q) * X m p)) * (if p = q then (1 : ℝ) else 0) := by
    intro p l₁ m q
    rw [← Finset.mul_sum, o1_col2 ig cg hcol hcgs p q]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l₁ _ =>
    Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun q _ => hcolpt p l₁ m q))))]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l₁ _ =>
    Finset.sum_congr rfl (fun m _ =>
      o1_sum_ite (fun q => ig l₁ m * ((g1 l₁ v q - g0 l₁ v q) * X m p)) p)))]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun l₁ _ => Finset.sum_comm)]
  rw [show (∑ l₁ : Fin n, ∑ m : Fin n, ∑ p : Fin n,
      ig l₁ m * ((g1 l₁ v p - g0 l₁ v p) * X m p))
    = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (ig a b * (g1 a v c * X b c) - ig a b * (g0 a v c * X b c)) from
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => by ring)))]
  simp only [Finset.sum_sub_distrib]

private lemma o1_quadB
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a) (v : Fin n) :
    (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
      ig k₁ p * (ig l₁ m * (X m p * (∑ q : Fin n, (g1 k₁ v q - g0 k₁ v q) * cg q l₁))))
    = (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a v c * X c b))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a v c * X c b)) := by
  have hpt : ∀ k₁ p l₁ m : Fin n,
      ig k₁ p * (ig l₁ m * (X m p * (∑ q : Fin n, (g1 k₁ v q - g0 k₁ v q) * cg q l₁)))
      = ∑ q : Fin n,
          (ig k₁ p * ((g1 k₁ v q - g0 k₁ v q) * X m p)) * (ig l₁ m * cg q l₁) := by
    intro k₁ p l₁ m
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  rw [Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
    Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => hpt k₁ p l₁ m))))]
  rw [o1_sink4mid (fun k₁ p l₁ m q =>
    (ig k₁ p * ((g1 k₁ v q - g0 k₁ v q) * X m p)) * (ig l₁ m * cg q l₁))]
  have hcolpt : ∀ k₁ p m q : Fin n,
      (∑ l₁ : Fin n,
        (ig k₁ p * ((g1 k₁ v q - g0 k₁ v q) * X m p)) * (ig l₁ m * cg q l₁))
      = (ig k₁ p * ((g1 k₁ v q - g0 k₁ v q) * X m p)) * (if m = q then (1 : ℝ) else 0) := by
    intro k₁ p m q
    rw [← Finset.mul_sum, o1_col2 ig cg hcol hcgs m q]
  rw [Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
    Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun q _ => hcolpt k₁ p m q))))]
  rw [Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
    Finset.sum_congr rfl (fun m _ =>
      o1_sum_ite (fun q => ig k₁ p * ((g1 k₁ v q - g0 k₁ v q) * X m p)) m)))]
  rw [show (∑ k₁ : Fin n, ∑ p : Fin n, ∑ m : Fin n,
      ig k₁ p * ((g1 k₁ v m - g0 k₁ v m) * X m p))
    = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (ig a b * (g1 a v c * X c b) - ig a b * (g0 a v c * X c b)) from
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => by ring)))]
  simp only [Finset.sum_sub_distrib]

end QuadCollapse

end O1Abstract

namespace O1Abstract

variable {n : ℕ}

private lemma o1_sum_ite2 (g : Fin n → ℝ) (p : Fin n) :
    (∑ q : Fin n, (if q = p then (1 : ℝ) else 0) * g q) = g p := by
  simp [ite_mul]

section EFshapes

variable (ig : Fin n → Fin n → ℝ) (g1 g0 : Fin n → Fin n → Fin n → ℝ)
    (f3 : Fin n → Fin n → Fin n → ℝ)

private lemma sum_sub_contract (u v : Fin n) :
    (∑ k : Fin n, ∑ p : Fin n, ig k p * (∑ q : Fin n, (g1 u v q - g0 u v q) * f3 p q k))
    = (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g1 u v q * f3 p q k))
      - (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g0 u v q * f3 p q k)) := by
  simp only [Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]

private lemma sum_contract_swap (ga : Fin n → Fin n → Fin n → ℝ)
    (hgas : ∀ a b k : Fin n, ga a b k = ga b a k) (u v : Fin n) :
    (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (ga u v q * f3 p q k))
    = ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (ga v u q * f3 p q k) :=
  Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun p _ =>
    Finset.sum_congr rfl (fun q _ => by rw [hgas u v q])))

private lemma o1_vf0exp (u v : Fin n) :
    (∑ w : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * (g1 a b w - g0 a b w)) * f3 u v w)
    = (∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, ig a b * (g1 a b w * f3 u v w))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, ig a b * (g0 a b w * f3 u v w)) := by
  rw [show (∑ w : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * (g1 a b w - g0 a b w)) * f3 u v w)
      = ∑ w : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (ig a b * (g1 a b w * f3 u v w) - ig a b * (g0 a b w * f3 u v w)) from
    Finset.sum_congr rfl (fun w _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun b _ => by ring)))]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  simp only [Finset.sum_sub_distrib]

end EFshapes

section DerivedHyps

private lemma o1_hgb2 (ig cg : Fin n → Fin n → ℝ) (gb g1 : Fin n → Fin n → Fin n → ℝ)
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a)
    (hga1 : ∀ a b k : Fin n, g1 a b k = (1 / 2 : ℝ) * ∑ l : Fin n, ig k l * gb a b l)
    (a b l : Fin n) :
    gb a b l = 2 * ∑ c : Fin n, cg l c * g1 a b c := by
  have h1 : (∑ c : Fin n, cg l c * g1 a b c)
      = ∑ c : Fin n, ∑ m : Fin n, (cg l c * ig c m) * ((1 / 2 : ℝ) * gb a b m) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hga1 a b c, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have h2 : (∑ c : Fin n, ∑ m : Fin n, (cg l c * ig c m) * ((1 / 2 : ℝ) * gb a b m))
      = ∑ m : Fin n, (if m = l then (1 : ℝ) else 0) * ((1 / 2 : ℝ) * gb a b m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_mul, o1_col4 ig cg hcol hcgs l m]
  rw [h1, h2, o1_sum_ite2 (fun m => (1 / 2 : ℝ) * gb a b m) l]
  ring

private lemma o1_hdg2 (ig cg : Fin n → Fin n → ℝ) (dg gb g1 : Fin n → Fin n → Fin n → ℝ)
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a)
    (hgbdef : ∀ a b l : Fin n, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgs : ∀ m a b : Fin n, dg m a b = dg m b a)
    (hga1 : ∀ a b k : Fin n, g1 a b k = (1 / 2 : ℝ) * ∑ l : Fin n, ig k l * gb a b l)
    (m u v : Fin n) :
    dg m u v = (∑ c : Fin n, cg v c * g1 m u c) + (∑ c : Fin n, cg u c * g1 m v c) := by
  have h1 : dg m u v = (1 / 2 : ℝ) * (gb m u v + gb m v u) := by
    rw [hgbdef m u v, hgbdef m v u, hdgs m v u, hdgs u v m, hdgs v u m]
    ring
  rw [h1, o1_hgb2 ig cg gb g1 hcol hcgs hga1 m u v,
    o1_hgb2 ig cg gb g1 hcol hcgs hga1 m v u]
  ring

private lemma o1_hdig2 (ig cg : Fin n → Fin n → ℝ) (dg gb dig g1 : Fin n → Fin n → Fin n → ℝ)
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a)
    (hgbdef : ∀ a b l : Fin n, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgs : ∀ m a b : Fin n, dg m a b = dg m b a)
    (hga1 : ∀ a b k : Fin n, g1 a b k = (1 / 2 : ℝ) * ∑ l : Fin n, ig k l * gb a b l)
    (hdig : ∀ m a b : Fin n, dig m a b
      = -(∑ x : Fin n, ∑ y : Fin n, ig a x * ig y b * dg m x y))
    (m a b : Fin n) :
    dig m a b = -(∑ p : Fin n, (ig a p * g1 m p b + ig p b * g1 m p a)) := by
  have hsub : ∀ x y : Fin n, ig a x * ig y b * dg m x y
      = (∑ c : Fin n, (ig a x * g1 m x c) * (cg y c * ig y b))
        + ∑ c : Fin n, (ig y b * g1 m y c) * (ig a x * cg x c) := by
    intro x y
    rw [o1_hdg2 ig cg dg gb g1 hcol hcgs hgbdef hdgs hga1 m x y]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun c _ => by ring)
    · exact Finset.sum_congr rfl (fun c _ => by ring)
  have h0 : (∑ x : Fin n, ∑ y : Fin n, ig a x * ig y b * dg m x y)
      = (∑ x : Fin n, ∑ y : Fin n, ∑ c : Fin n, (ig a x * g1 m x c) * (cg y c * ig y b))
        + ∑ x : Fin n, ∑ y : Fin n, ∑ c : Fin n, (ig y b * g1 m y c) * (ig a x * cg x c) := by
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hsub x y))]
    simp only [Finset.sum_add_distrib]
  have hP1 : (∑ x : Fin n, ∑ y : Fin n, ∑ c : Fin n, (ig a x * g1 m x c) * (cg y c * ig y b))
      = ∑ p : Fin n, ig a p * g1 m p b := by
    have e1 : ∀ x : Fin n,
        (∑ y : Fin n, ∑ c : Fin n, (ig a x * g1 m x c) * (cg y c * ig y b))
        = ∑ c : Fin n, (ig a x * g1 m x c) * (if b = c then (1 : ℝ) else 0) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [← Finset.mul_sum, hcol b c]
    rw [Finset.sum_congr rfl (fun x _ => e1 x)]
    exact Finset.sum_congr rfl (fun x _ => o1_sum_ite (fun c => ig a x * g1 m x c) b)
  have hP2 : (∑ x : Fin n, ∑ y : Fin n, ∑ c : Fin n, (ig y b * g1 m y c) * (ig a x * cg x c))
      = ∑ p : Fin n, ig p b * g1 m p a := by
    have e2 : ∀ y c : Fin n, (∑ x : Fin n, (ig y b * g1 m y c) * (ig a x * cg x c))
        = (ig y b * g1 m y c) * (if a = c then (1 : ℝ) else 0) := by
      intro y c
      rw [← Finset.mul_sum, o1_col3 ig cg hcol higs a c]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun c _ => e2 y c))]
    exact Finset.sum_congr rfl (fun y _ => o1_sum_ite (fun c => ig y b * g1 m y c) a)
  rw [hdig m a b, h0, hP1, hP2, ← Finset.sum_add_distrib]

end DerivedHyps

end O1Abstract

namespace O1Abstract

variable {n : ℕ}

private lemma o1_neg_push (c d : ℝ) (P : Fin n → Fin n → ℝ) :
    c * ((-(∑ q : Fin n, ∑ p : Fin n, P q p)) * d)
    = ∑ q : Fin n, ∑ p : Fin n, -(P q p * (d * c)) := by
  rw [show c * ((-(∑ q : Fin n, ∑ p : Fin n, P q p)) * d)
      = -((∑ q : Fin n, ∑ p : Fin n, P q p) * (d * c)) from by ring]
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]

private lemma o1_neg_push1 (t : ℝ) (P : Fin n → Fin n → ℝ) :
    (-(∑ q : Fin n, ∑ p : Fin n, P q p)) * t
    = ∑ q : Fin n, ∑ p : Fin n, -(P q p * t) := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]

private lemma o1_sum_ite' (g : Fin n → ℝ) (p : Fin n) :
    (∑ q : Fin n, g q * (if q = p then (1 : ℝ) else 0)) = g p := by
  simp [mul_ite]

private lemma o1_neg_push3 (c d : ℝ) (X : Fin n → ℝ) :
    c * (d * (-(∑ q : Fin n, X q))) = ∑ q : Fin n, -(X q * (d * c)) := by
  rw [show c * (d * (-(∑ q : Fin n, X q))) = -((∑ q : Fin n, X q) * (d * c)) from by ring]
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]

section RQ3

variable (ig cg : Fin n → Fin n → ℝ) (g1 g0 f3 : Fin n → Fin n → Fin n → ℝ)

private lemma o1_rq3
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hf3s : ∀ d a b : Fin n, f3 d a b = f3 d b a) (u v : Fin n) :
    (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n,
      (-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u p q * ig q b)) * (g1 a b k - g0 a b k)))
    = -(∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
        ig k₁ p * (ig l₁ m * (f3 u m p * (∑ q : Fin n, (g1 k₁ l₁ q - g0 k₁ l₁ q) * cg q v)))) := by
  have hflat : (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n,
      (-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u p q * ig q b)) * (g1 a b k - g0 a b k)))
      = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ q : Fin n, ∑ p : Fin n,
          -((ig a p * f3 u p q * ig q b) * ((g1 a b k - g0 a b k) * cg k v)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact o1_neg_push (cg k v) (g1 a b k - g0 a b k) (fun q p => ig a p * f3 u p q * ig q b)
  rw [hflat]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun q _ => Finset.sum_comm)))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  have hrhs : (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
      ig k₁ p * (ig l₁ m * (f3 u m p * (∑ q : Fin n, (g1 k₁ l₁ q - g0 k₁ l₁ q) * cg q v))))
      = ∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n, ∑ q : Fin n,
          ig k₁ p * (ig l₁ m * (f3 u m p * ((g1 k₁ l₁ q - g0 k₁ l₁ q) * cg q v))) := by
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
      Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => ?_))))
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [hrhs]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun x2 _ =>
    Finset.sum_congr rfl (fun x3 _ => Finset.sum_congr rfl (fun x4 _ =>
      Finset.sum_congr rfl (fun x5 _ => ?_)))))
  rw [higs x4 x3, hf3s u x2 x4]
  ring

end RQ3

section RG7

variable (ig cg : Fin n → Fin n → ℝ) (gb g1 f3 : Fin n → Fin n → Fin n → ℝ)

private lemma o1_rg7
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hgb2 : ∀ a b l : Fin n, gb a b l = 2 * ∑ c : Fin n, cg l c * g1 a b c)
    (u v : Fin n) :
    (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
      ∑ l : Fin n, (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u p q * ig q l)) * gb a b l)))
    = -(∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, ig a b * (g1 a b w * f3 u v w)) := by
  have hinner : ∀ k a b : Fin n,
      ((1 / 2 : ℝ) * ∑ l : Fin n,
        (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u p q * ig q l)) * gb a b l)
      = -(∑ q : Fin n, (∑ p : Fin n, ig k p * f3 u p q) * g1 a b q) := by
    intro k a b
    have hpt1 : ∀ l : Fin n,
        (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u p q * ig q l)) * gb a b l
        = ∑ c : Fin n, ∑ q : Fin n, ∑ p : Fin n,
            ((-2 : ℝ) * ((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c) := by
      intro l
      rw [hgb2 a b l]
      rw [show (2 : ℝ) * ∑ c : Fin n, cg l c * g1 a b c
          = ∑ c : Fin n, 2 * (cg l c * g1 a b c) from Finset.mul_sum _ _ _]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [o1_neg_push1 (2 * (cg l c * g1 a b c)) (fun q p => ig k p * f3 u p q * ig q l)]
      refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_))
      ring
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun l _ => congrArg (HMul.hMul (1 / 2 : ℝ)) (hpt1 l))]
    have hro : (∑ l : Fin n, (1 / 2 : ℝ) * ∑ c : Fin n, ∑ q : Fin n, ∑ p : Fin n,
        ((-2 : ℝ) * ((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c))
        = ∑ c : Fin n, ∑ q : Fin n, ∑ p : Fin n, ∑ l : Fin n,
            (1 / 2 : ℝ) * (((-2 : ℝ) * ((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c)) := by
      rw [show (∑ l : Fin n, (1 / 2 : ℝ) * ∑ c : Fin n, ∑ q : Fin n, ∑ p : Fin n,
          ((-2 : ℝ) * ((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c))
          = ∑ l : Fin n, ∑ c : Fin n, ∑ q : Fin n, ∑ p : Fin n,
              (1 / 2 : ℝ) * (((-2 : ℝ) * ((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c)) from
        Finset.sum_congr rfl (fun l _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [Finset.mul_sum])]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_comm]
    rw [hro]
    have hcolstep : ∀ c q p : Fin n,
        (∑ l : Fin n, (1 / 2 : ℝ) *
          (((-2 : ℝ) * ((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c)))
        = (-((ig k p * f3 u p q) * g1 a b c)) * (if q = c then (1 : ℝ) else 0) := by
      intro c q p
      rw [show (∑ l : Fin n, (1 / 2 : ℝ) *
          (((-2 : ℝ) * ((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c)))
          = ∑ l : Fin n, (-((ig k p * f3 u p q) * g1 a b c)) * (ig q l * cg l c) from
        Finset.sum_congr rfl (fun l _ => by ring)]
      rw [← Finset.mul_sum, o1_col3 ig cg hcol higs q c]
    rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun q _ =>
      Finset.sum_congr rfl (fun p _ => hcolstep c q p)))]
    have hite : (∑ c : Fin n, ∑ q : Fin n, ∑ p : Fin n,
        (-((ig k p * f3 u p q) * g1 a b c)) * (if q = c then (1 : ℝ) else 0))
        = ∑ q : Fin n, ∑ p : Fin n, -((ig k p * f3 u p q) * g1 a b q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      exact o1_sum_ite (fun c => -((ig k p * f3 u p q) * g1 a b c)) q
    rw [hite]
    rw [show (∑ q : Fin n, ∑ p : Fin n, -((ig k p * f3 u p q) * g1 a b q))
        = ∑ q : Fin n, -((∑ p : Fin n, ig k p * f3 u p q) * g1 a b q) from
      Finset.sum_congr rfl (fun q _ => by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul])]
    rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl (fun k _ => congrArg (HMul.hMul (cg k v))
    (Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      congrArg (HMul.hMul (ig a b)) (hinner k a b)))))]
  have hflat2 : (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n,
      ig a b * (-(∑ q : Fin n, (∑ p : Fin n, ig k p * f3 u p q) * g1 a b q))))
      = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ q : Fin n, ∑ p : Fin n,
          (-((f3 u p q * (ig a b * g1 a b q))) * (cg k v * ig k p)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [o1_neg_push3 (cg k v) (ig a b)
      (fun q => (∑ p : Fin n, ig k p * f3 u p q) * g1 a b q)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [show -((∑ p : Fin n, ig k p * f3 u p q) * g1 a b q * (ig a b * cg k v))
        = ∑ p : Fin n, -((f3 u p q * (ig a b * g1 a b q)) * (cg k v * ig k p)) from by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hflat2]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun q _ => Finset.sum_comm)))]
  have hcolk : ∀ a b q p : Fin n,
      (∑ k : Fin n, (-((f3 u p q * (ig a b * g1 a b q))) * (cg k v * ig k p)))
      = (-((f3 u p q * (ig a b * g1 a b q)))) * (if p = v then (1 : ℝ) else 0) := by
    intro a b q p
    rw [← Finset.mul_sum, hcol p v]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => hcolk a b q p))))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun q _ =>
      o1_sum_ite' (fun p => -((f3 u p q * (ig a b * g1 a b q)))) v)))]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ q : Fin n, -((f3 u v q * (ig a b * g1 a b q))))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ q : Fin n, -(ig a b * (g1 a b q * f3 u v q)) from
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun q _ => by ring)))]
  simp only [Finset.sum_neg_distrib]

end RG7

end O1Abstract

namespace O1Abstract

variable {n : ℕ}

private lemma o1_neg_push1d (t : ℝ) (P : Fin n → ℝ) :
    (-(∑ p : Fin n, P p)) * t = ∑ p : Fin n, -(P p * t) := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]

private lemma o1_sum3_add (F G : Fin n → Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F a b c)
      + (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, G a b c)
    = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (F a b c + G a b c) := by
  simp only [Finset.sum_add_distrib]

private lemma o1_abswap3 (H : Fin n → Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n, H a b p)
    = ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n, H b a p :=
  Finset.sum_comm

section RF1

variable (ig cg : Fin n → Fin n → ℝ) (dig g1 f3 : Fin n → Fin n → Fin n → ℝ)

private lemma o1_rf1a
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hf3s : ∀ d a b : Fin n, f3 d a b = f3 d b a)
    (hg1s : ∀ a b k : Fin n, g1 a b k = g1 b a k)
    (hdig2 : ∀ m a b : Fin n, dig m a b
      = -(∑ p : Fin n, (ig a p * g1 m p b + ig p b * g1 m p a)))
    (u v : Fin n) :
    (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n, dig u a b * ((1 / 2 : ℝ) *
      ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b))))
    = -(∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a u c * f3 b v c))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a u c * f3 c v b))
      + (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a u c * f3 v b c)) := by
  have hflat : (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n, dig u a b * ((1 / 2 : ℝ) *
      ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b))))
      = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
          (dig u a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * (cg k v * ig k l) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [hflat]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
  have hcolk : ∀ a b l : Fin n,
      (∑ k : Fin n,
        (dig u a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * (cg k v * ig k l))
      = (dig u a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b)))
          * (if l = v then (1 : ℝ) else 0) := by
    intro a b l
    rw [← Finset.mul_sum, hcol l v]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun l _ => hcolk a b l)))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    o1_sum_ite' (fun l => dig u a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) v))]
  have h2 : ∀ a b : Fin n,
      dig u a b * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b))
      = ∑ p : Fin n,
          (-((ig a p * g1 u p b) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b)))
           + -((ig p b * g1 u p a) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b)))) := by
    intro a b
    rw [hdig2 u a b, o1_neg_push1d ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b))
      (fun p => ig a p * g1 u p b + ig p b * g1 u p a)]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => h2 a b))]
  simp only [Finset.sum_add_distrib]
  have hmerge : (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
      -((ig p b * g1 u p a) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b))))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          -((ig a p * g1 u p b) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b))) := by
    rw [o1_abswap3 (fun a b p =>
      -((ig p b * g1 u p a) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b))))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun p _ => ?_)))
    rw [higs p a, hf3s v b a]
    ring
  rw [hmerge]
  rw [o1_sum3_add
    (fun a b p => -((ig a p * g1 u p b) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b))))
    (fun a b p => -((ig a p * g1 u p b) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b))))]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
      (-((ig a p * g1 u p b) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b)))
       + -((ig a p * g1 u p b) * ((1 / 2 : ℝ) * (f3 a v b + f3 b v a - f3 v a b)))))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          ((-((ig a p * g1 u p b) * f3 a v b) + -((ig a p * g1 u p b) * f3 b v a))
           + (ig a p * g1 u p b) * f3 v a b) from
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun p _ => by ring)))]
  simp only [Finset.sum_add_distrib]
  have hT1 : (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n, -((ig a p * g1 u p b) * f3 a v b))
      = -(∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a u c * f3 b v c)) := by
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    rw [show (∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n, -((ig a p * g1 u p b) * f3 a v b))
        = ∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n, -(ig p a * (g1 p u b * f3 a v b)) from
      Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun b _ => by rw [higs a p, hg1s u p b]; ring)))]
    simp only [Finset.sum_neg_distrib]
  have hT2 : (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n, -((ig a p * g1 u p b) * f3 b v a))
      = -(∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a u c * f3 c v b)) := by
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    rw [show (∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n, -((ig a p * g1 u p b) * f3 b v a))
        = ∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n, -(ig p a * (g1 p u b * f3 b v a)) from
      Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun b _ => by rw [higs a p, hg1s u p b]; ring)))]
    simp only [Finset.sum_neg_distrib]
  have hT3 : (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n, (ig a p * g1 u p b) * f3 v a b)
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g1 a u c * f3 v b c) := by
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => by rw [higs a p, hg1s u p b]; ring)))
  rw [hT1, hT2, hT3]
  ring

end RF1

end O1Abstract

namespace O1Abstract

variable {n : ℕ}

private lemma o1_ftriple3 (f3 : Fin n → Fin n → Fin n → ℝ) (W : Fin n → Fin n → Fin n → ℝ)
    (hW : ∀ a b l : Fin n, W a b l = W b a l) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, W a b l * (f3 a l b + f3 b l a - f3 l a b))
    = 2 * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, W a b l * f3 a l b)
      - (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, W a b l * f3 l a b) := by
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, W a b l * (f3 a l b + f3 b l a - f3 l a b))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
          ((W a b l * f3 a l b + W a b l * f3 b l a) - W a b l * f3 l a b) from
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => by ring)))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hAB : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, W a b l * f3 b l a)
      = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, W a b l * f3 a l b := by
    rw [o1_abswap3 (fun a b l => W a b l * f3 b l a)]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => ?_)))
    rw [hW b a l]
  rw [hAB]
  ring

private lemma o1_ftriple5 (f3 : Fin n → Fin n → Fin n → ℝ)
    (W : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hW : ∀ a b l p k : Fin n, W a b l p k = W b a l p k) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      W a b l p k * (f3 a l b + f3 b l a - f3 l a b))
    = 2 * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        W a b l p k * f3 a l b)
      - (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        W a b l p k * f3 l a b) := by
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      W a b l p k * (f3 a l b + f3 b l a - f3 l a b))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          ((W a b l p k * f3 a l b + W a b l p k * f3 b l a) - W a b l p k * f3 l a b) from
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun k _ => by ring)))))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hAB : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      W a b l p k * f3 b l a)
      = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          W a b l p k * f3 a l b := by
    rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        W a b l p k * f3 b l a)
        = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            W b a l p k * f3 a l b from Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun k _ => ?_)))))
    rw [hW b a l p k]
  rw [hAB]
  ring

end O1Abstract

namespace O1Abstract

variable {n : ℕ}

section RF1B

variable (ig cg : Fin n → Fin n → ℝ) (dig g1 f3 : Fin n → Fin n → Fin n → ℝ)

private lemma o1_rf1b
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hdig2 : ∀ m a b : Fin n, dig m a b
      = -(∑ p : Fin n, (ig a p * g1 m p b + ig p b * g1 m p a)))
    (u v : Fin n) :
    (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
      ∑ l : Fin n, dig u k l * (f3 a l b + f3 b l a - f3 l a b))))
    = -(∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g1 u v q * f3 p q k))
      + (1 / 2 : ℝ) * (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g1 u v q * f3 q p k))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          ig a b * (ig p l * (f3 a l b * (g1 u p k * cg k v))))
      + (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          ig a b * (ig p l * (f3 l a b * (g1 u p k * cg k v)))) := by
  have hflat : (∑ k : Fin n, cg k v * (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
      ∑ l : Fin n, dig u k l * (f3 a l b + f3 b l a - f3 l a b))))
      = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          ((-((ig a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * g1 u p l))
              * (cg k v * ig k p)
           + -(ig a b * (ig p l * ((1 / 2 : ℝ) *
              ((f3 a l b + f3 b l a - f3 l a b) * (g1 u p k * cg k v)))))) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hdig2 u k l, o1_neg_push1d (f3 a l b + f3 b l a - f3 l a b)
      (fun p => ig k p * g1 u p l + ig p l * g1 u p k)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hflat]
  simp only [Finset.sum_add_distrib]
  have hS1 : (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n,
      (-((ig a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * g1 u p l))
        * (cg k v * ig k p))
      = -(∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g1 u v q * f3 p q k))
        + (1 / 2 : ℝ) * (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            ig k p * (g1 u v q * f3 q p k)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => Finset.sum_comm)))]
    have hck : ∀ a b l p : Fin n,
        (∑ k : Fin n,
          (-((ig a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * g1 u p l))
            * (cg k v * ig k p))
        = (-((ig a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * g1 u p l))
            * (if p = v then (1 : ℝ) else 0) := by
      intro a b l p
      rw [← Finset.mul_sum, hcol p v]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p _ => hck a b l p))))]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => o1_sum_ite' (fun p =>
        -((ig a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * g1 u p l)) v)))]
    rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
        -((ig a b * ((1 / 2 : ℝ) * (f3 a l b + f3 b l a - f3 l a b))) * g1 u v l))
        = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
            (-((1 / 2 : ℝ) * (ig a b * g1 u v l))) * (f3 a l b + f3 b l a - f3 l a b) from
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun l _ => by ring)))]
    rw [o1_ftriple3 f3 (fun a b l => -((1 / 2 : ℝ) * (ig a b * g1 u v l)))
      (fun a b l => by
        rw [higs a b])]
    have hE : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
        (-((1 / 2 : ℝ) * (ig a b * g1 u v l))) * f3 a l b)
        = (-(1 / 2 : ℝ)) * (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            ig k p * (g1 u v q * f3 p q k)) := by
      rw [Finset.sum_comm]
      rw [show (∑ b : Fin n, ∑ a : Fin n, ∑ l : Fin n,
          (-((1 / 2 : ℝ) * (ig a b * g1 u v l))) * f3 a l b)
          = ∑ b : Fin n, ∑ a : Fin n, ∑ l : Fin n,
              (-(1 / 2 : ℝ)) * (ig b a * (g1 u v l * f3 a l b)) from
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ =>
          Finset.sum_congr rfl (fun l _ => by rw [higs a b]; ring)))]
      simp only [← Finset.mul_sum]
    have hF : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
        (-((1 / 2 : ℝ) * (ig a b * g1 u v l))) * f3 l a b)
        = (-(1 / 2 : ℝ)) * (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            ig k p * (g1 u v q * f3 q p k)) := by
      rw [Finset.sum_comm]
      rw [show (∑ b : Fin n, ∑ a : Fin n, ∑ l : Fin n,
          (-((1 / 2 : ℝ) * (ig a b * g1 u v l))) * f3 l a b)
          = ∑ b : Fin n, ∑ a : Fin n, ∑ l : Fin n,
              (-(1 / 2 : ℝ)) * (ig b a * (g1 u v l * f3 l a b)) from
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ =>
          Finset.sum_congr rfl (fun l _ => by rw [higs a b]; ring)))]
      simp only [← Finset.mul_sum]
    rw [hE, hF]
    ring
  have hS2 : (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n,
      -(ig a b * (ig p l * ((1 / 2 : ℝ) *
        ((f3 a l b + f3 b l a - f3 l a b) * (g1 u p k * cg k v))))))
      = -(∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          ig a b * (ig p l * (f3 a l b * (g1 u p k * cg k v))))
        + (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          ig a b * (ig p l * (f3 l a b * (g1 u p k * cg k v)))) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun l _ => Finset.sum_comm)))]
    rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        -(ig a b * (ig p l * ((1 / 2 : ℝ) *
          ((f3 a l b + f3 b l a - f3 l a b) * (g1 u p k * cg k v))))))
        = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (-((1 / 2 : ℝ) * (ig a b * (ig p l * (g1 u p k * cg k v)))))
              * (f3 a l b + f3 b l a - f3 l a b) from
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p _ =>
          Finset.sum_congr rfl (fun k _ => by ring)))))]
    rw [o1_ftriple5 f3
      (fun a b l p k => -((1 / 2 : ℝ) * (ig a b * (ig p l * (g1 u p k * cg k v)))))
      (fun a b l p k => by
        rw [higs a b])]
    have hR1 : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (-((1 / 2 : ℝ) * (ig a b * (ig p l * (g1 u p k * cg k v))))) * f3 a l b)
        = (-(1 / 2 : ℝ)) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            ig a b * (ig p l * (f3 a l b * (g1 u p k * cg k v)))) := by
      rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          (-((1 / 2 : ℝ) * (ig a b * (ig p l * (g1 u p k * cg k v))))) * f3 a l b)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
              (-(1 / 2 : ℝ)) * (ig a b * (ig p l * (f3 a l b * (g1 u p k * cg k v)))) from
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p _ =>
            Finset.sum_congr rfl (fun k _ => by ring)))))]
      simp only [← Finset.mul_sum]
    have hR2 : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (-((1 / 2 : ℝ) * (ig a b * (ig p l * (g1 u p k * cg k v))))) * f3 l a b)
        = (-(1 / 2 : ℝ)) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            ig a b * (ig p l * (f3 l a b * (g1 u p k * cg k v)))) := by
      rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          (-((1 / 2 : ℝ) * (ig a b * (ig p l * (g1 u p k * cg k v))))) * f3 l a b)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
              (-(1 / 2 : ℝ)) * (ig a b * (ig p l * (f3 l a b * (g1 u p k * cg k v)))) from
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun p _ =>
            Finset.sum_congr rfl (fun k _ => by ring)))))]
      simp only [← Finset.mul_sum]
    rw [hR1, hR2]
    ring
  rw [hS1, hS2]
  ring

end RF1B

private lemma o1_mul_sum_sum (x y : ℝ) (A B : Fin n → ℝ) :
    (x * (y * ∑ l : Fin n, A l)) * (∑ c : Fin n, B c)
    = ∑ l : Fin n, ∑ c : Fin n, (y * (x * B c)) * A l := by
  rw [show (x * (y * ∑ l : Fin n, A l)) * (∑ c : Fin n, B c)
      = (∑ l : Fin n, A l) * (∑ c : Fin n, B c) * (x * y) from by ring]
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun c _ => by ring)

section RLVF

variable (ig cg : Fin n → Fin n → ℝ) (dg g1 f3 : Fin n → Fin n → Fin n → ℝ)

private lemma o1_rlvf
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a)
    (hg1s : ∀ a b k : Fin n, g1 a b k = g1 b a k)
    (hdg2 : ∀ m a b : Fin n, dg m a b
      = (∑ c : Fin n, cg b c * g1 m a c) + (∑ c : Fin n, cg a c * g1 m b c))
    (u v : Fin n) :
    (∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
      ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b))) * dg k u v)
    = (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        ig a b * (ig p l * (f3 a l b * (g1 u p k * cg k v))))
      + (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        ig a b * (ig p l * (f3 a l b * (g1 v p k * cg k u))))
      - (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        ig a b * (ig p l * (f3 l a b * (g1 u p k * cg k v))))
      - (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        ig a b * (ig p l * (f3 l a b * (g1 v p k * cg k u)))) := by
  have hsplit : (∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
      ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b))) * dg k u v)
      = (∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
          ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
            * (∑ c : Fin n, cg v c * g1 k u c))
        + ∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
              * (∑ c : Fin n, cg u c * g1 k v c) := by
    rw [show (∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
        ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b))) * dg k u v)
        = ∑ k : Fin n, ((∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
              * (∑ c : Fin n, cg v c * g1 k u c)
           + (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
              * (∑ c : Fin n, cg u c * g1 k v c)) from
      Finset.sum_congr rfl (fun k _ => by rw [hdg2 k u v, mul_add])]
    rw [Finset.sum_add_distrib]
  rw [hsplit]
  have hhalf : ∀ u' v' : Fin n,
      (∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
        ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
          * (∑ c : Fin n, cg v' c * g1 k u' c))
      = (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          ig a b * (ig p l * (f3 a l b * (g1 u' p k * cg k v'))))
        - (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          ig a b * (ig p l * (f3 l a b * (g1 u' p k * cg k v')))) := by
    intro u' v'
    have hflat : (∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
        ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
          * (∑ c : Fin n, cg v' c * g1 k u' c))
        = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ c : Fin n,
            ((1 / 2 : ℝ) * (ig a b * (ig k l * (cg v' c * g1 k u' c))))
              * (f3 a l b + f3 b l a - f3 l a b) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [o1_mul_sum_sum (ig a b) (1 / 2 : ℝ)
        (fun l => ig k l * (f3 a l b + f3 b l a - f3 l a b))
        (fun c => cg v' c * g1 k u' c)]
      refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun c _ => ?_))
      ring
    rw [hflat]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
    rw [o1_ftriple5 f3
      (fun a b l k c => (1 / 2 : ℝ) * (ig a b * (ig k l * (cg v' c * g1 k u' c))))
      (fun a b l k c => by
        rw [higs a b])]
    have hB1 : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ c : Fin n,
        ((1 / 2 : ℝ) * (ig a b * (ig k l * (cg v' c * g1 k u' c)))) * f3 a l b)
        = (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            ig a b * (ig p l * (f3 a l b * (g1 u' p k * cg k v')))) := by
      rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ c : Fin n,
          ((1 / 2 : ℝ) * (ig a b * (ig k l * (cg v' c * g1 k u' c)))) * f3 a l b)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ c : Fin n,
              (1 / 2 : ℝ) * (ig a b * (ig k l * (f3 a l b * (g1 u' k c * cg c v')))) from
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ =>
            Finset.sum_congr rfl (fun c _ => by
              rw [hcgs v' c, hg1s k u' c]; ring)))))]
      simp only [← Finset.mul_sum]
    have hB2 : (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ c : Fin n,
        ((1 / 2 : ℝ) * (ig a b * (ig k l * (cg v' c * g1 k u' c)))) * f3 l a b)
        = (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            ig a b * (ig p l * (f3 l a b * (g1 u' p k * cg k v')))) := by
      rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ c : Fin n,
          ((1 / 2 : ℝ) * (ig a b * (ig k l * (cg v' c * g1 k u' c)))) * f3 l a b)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ c : Fin n,
              (1 / 2 : ℝ) * (ig a b * (ig k l * (f3 l a b * (g1 u' k c * cg c v')))) from
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ =>
            Finset.sum_congr rfl (fun c _ => by
              rw [hcgs v' c, hg1s k u' c]; ring)))))]
      simp only [← Finset.mul_sum]
    rw [hB1, hB2]
    ring
  rw [hhalf u v, hhalf v u]
  ring

end RLVF

end O1Abstract

namespace O1Abstract

variable {n : ℕ}

section Tail

variable (ig : Fin n → Fin n → ℝ) (g0 f3 : Fin n → Fin n → Fin n → ℝ)

private lemma o1_tail
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hg0s : ∀ a b k : Fin n, g0 a b k = g0 b a k)
    (hf3s : ∀ d a b : Fin n, f3 d a b = f3 d b a)
    (i j : Fin n) :
    (∑ k₁ : Fin n, ∑ l : Fin n, ig k₁ l *
      ((-(∑ r : Fin n, (g0 l j r * f3 i r k₁ + g0 l k₁ r * f3 i j r + g0 i l r * f3 r j k₁
          + g0 i j r * f3 l r k₁ + g0 i k₁ r * f3 l j r)))
       + (-(∑ r : Fin n, (g0 l i r * f3 j r k₁ + g0 l k₁ r * f3 j i r + g0 j l r * f3 r i k₁
          + g0 j i r * f3 l r k₁ + g0 j k₁ r * f3 l i r)))
       - (-(∑ r : Fin n, (g0 j l r * f3 i r k₁ + g0 j k₁ r * f3 i l r + g0 i j r * f3 r l k₁
          + g0 i l r * f3 j r k₁ + g0 i k₁ r * f3 j l r)))))
    = (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 i b c))
      + (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 j b c))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 c j b))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 c i b))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 b j c))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 b i c))
      - 2 * (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g0 i j q * f3 p q k))
      + (∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g0 i j q * f3 q p k))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, ig a b * (g0 a b w * f3 i j w))
      - (∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, ig a b * (g0 a b w * f3 j i w)) := by
  have hcomb : ∀ k₁ l : Fin n, ig k₁ l *
      ((-(∑ r : Fin n, (g0 l j r * f3 i r k₁ + g0 l k₁ r * f3 i j r + g0 i l r * f3 r j k₁
          + g0 i j r * f3 l r k₁ + g0 i k₁ r * f3 l j r)))
       + (-(∑ r : Fin n, (g0 l i r * f3 j r k₁ + g0 l k₁ r * f3 j i r + g0 j l r * f3 r i k₁
          + g0 j i r * f3 l r k₁ + g0 j k₁ r * f3 l i r)))
       - (-(∑ r : Fin n, (g0 j l r * f3 i r k₁ + g0 j k₁ r * f3 i l r + g0 i j r * f3 r l k₁
          + g0 i l r * f3 j r k₁ + g0 i k₁ r * f3 j l r))))
      = ∑ r : Fin n,
          (((ig k₁ l * (g0 j l r * f3 i r k₁) + ig k₁ l * (g0 j k₁ r * f3 i l r)
              + ig k₁ l * (g0 i j r * f3 r l k₁) + ig k₁ l * (g0 i l r * f3 j r k₁)
              + ig k₁ l * (g0 i k₁ r * f3 j l r))
            - (ig k₁ l * (g0 l j r * f3 i r k₁) + ig k₁ l * (g0 l k₁ r * f3 i j r)
              + ig k₁ l * (g0 i l r * f3 r j k₁) + ig k₁ l * (g0 i j r * f3 l r k₁)
              + ig k₁ l * (g0 i k₁ r * f3 l j r)))
           - (ig k₁ l * (g0 l i r * f3 j r k₁) + ig k₁ l * (g0 l k₁ r * f3 j i r)
              + ig k₁ l * (g0 j l r * f3 r i k₁) + ig k₁ l * (g0 j i r * f3 l r k₁)
              + ig k₁ l * (g0 j k₁ r * f3 l i r))) := by
    intro k₁ l
    rw [show ∀ P Q R : Fin n → ℝ, (-(∑ r : Fin n, P r)) + (-(∑ r : Fin n, Q r))
        - (-(∑ r : Fin n, R r)) = (∑ r : Fin n, R r) - (∑ r : Fin n, P r) - (∑ r : Fin n, Q r)
      from fun P Q R => by ring]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ => hcomb k₁ l))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hp1 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 l j r * f3 i r k₁))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 i b c) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l, hf3s i r k₁])))
  have hp2 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 l k₁ r * f3 i j r))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, ig a b * (g0 a b w * f3 i j w) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l])))
  have hp3 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 i l r * f3 r j k₁))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 c j b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l, hg0s i l r])))
  have hp4 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 i j r * f3 l r k₁))
      = ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g0 i j q * f3 p q k) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun r _ => by ring)))
  have hp5 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 i k₁ r * f3 l j r))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 b j c) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun r _ => by rw [hg0s i k₁ r])))
  have hq1 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 l i r * f3 j r k₁))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 j b c) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l, hf3s j r k₁])))
  have hq2 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 l k₁ r * f3 j i r))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, ig a b * (g0 a b w * f3 j i w) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l])))
  have hq3 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 j l r * f3 r i k₁))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 c i b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l, hg0s j l r])))
  have hq4 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 j i r * f3 l r k₁))
      = ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g0 i j q * f3 p q k) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun r _ => by rw [hg0s j i r])))
  have hq5 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 j k₁ r * f3 l i r))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 b i c) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun r _ => by rw [hg0s j k₁ r])))
  have hr1 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 j l r * f3 i r k₁))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 i b c) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l, hg0s j l r, hf3s i r k₁])))
  have hr2 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 j k₁ r * f3 i l r))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a j c * f3 i b c) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun r _ => by rw [hg0s j k₁ r])))
  have hr3 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 i j r * f3 r l k₁))
      = ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, ig k p * (g0 i j q * f3 q p k) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun r _ => by ring)))
  have hr4 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 i l r * f3 j r k₁))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 j b c) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k₁ _ =>
      Finset.sum_congr rfl (fun r _ => by rw [higs k₁ l, hg0s i l r, hf3s j r k₁])))
  have hr5 : (∑ k₁ : Fin n, ∑ l : Fin n, ∑ r : Fin n, ig k₁ l * (g0 i k₁ r * f3 j l r))
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ig a b * (g0 a i c * f3 j b c) :=
    Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun r _ => by rw [hg0s i k₁ r])))
  rw [hp1, hp2, hp3, hp4, hp5, hq1, hq2, hq3, hq4, hq5, hr1, hr2, hr3, hr4, hr5]
  ring

end Tail

end O1Abstract

namespace O1Abstract

variable {n : ℕ}

private lemma o1_master (ig cg : Fin n → Fin n → ℝ)
    (dg gb dig g1 g0 gbg f3 : Fin n → Fin n → Fin n → ℝ) (w1 : Fin n → ℝ)
    (hcol : ∀ l j : Fin n, (∑ k : Fin n, cg k j * ig k l) = if l = j then (1 : ℝ) else 0)
    (higs : ∀ a b : Fin n, ig a b = ig b a)
    (hcgs : ∀ a b : Fin n, cg a b = cg b a)
    (hf3s : ∀ d a b : Fin n, f3 d a b = f3 d b a)
    (hg1s : ∀ a b k : Fin n, g1 a b k = g1 b a k)
    (hg0s : ∀ a b k : Fin n, g0 a b k = g0 b a k)
    (hgbdef : ∀ a b l : Fin n, gb a b l = dg a l b + dg b l a - dg l a b)
    (hdgs : ∀ m a b : Fin n, dg m a b = dg m b a)
    (hga1 : ∀ a b k : Fin n, g1 a b k = (1 / 2 : ℝ) * ∑ l : Fin n, ig k l * gb a b l)
    (hdig : ∀ m a b : Fin n, dig m a b
      = -(∑ x : Fin n, ∑ y : Fin n, ig a x * ig y b * dg m x y))
    (i j : Fin n) :
    ((∑ w : Fin n, w1 w * f3 w i j)
      + ((∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 i m p * (∑ q : Fin n, (g1 l₁ j q - g0 l₁ j q) * cg q k₁))))
        - (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 i m p * (∑ q : Fin n, (g1 k₁ l₁ q - gbg k₁ l₁ q) * cg q j))))
        - (∑ w : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * (g1 a b w - g0 a b w)) * f3 i j w)
        - (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 m j p * (∑ q : Fin n, (g1 k₁ i q - g0 k₁ i q) * cg q l₁))))
        - (∑ k₁ : Fin n, ∑ p : Fin n,
            ig k₁ p * (∑ q : Fin n, (g1 j i q - g0 j i q) * f3 p q k₁))
        - (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 m j p * (∑ q : Fin n, (g1 l₁ i q - g0 l₁ i q) * cg q k₁)))))
      + ((∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 j m p * (∑ q : Fin n, (g1 l₁ i q - g0 l₁ i q) * cg q k₁))))
        - (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 j m p * (∑ q : Fin n, (g1 k₁ l₁ q - gbg k₁ l₁ q) * cg q i))))
        - (∑ w : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * (g1 a b w - g0 a b w)) * f3 j i w)
        - (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 m i p * (∑ q : Fin n, (g1 k₁ j q - g0 k₁ j q) * cg q l₁))))
        - (∑ k₁ : Fin n, ∑ p : Fin n,
            ig k₁ p * (∑ q : Fin n, (g1 i j q - g0 i j q) * f3 p q k₁))
        - (∑ k₁ : Fin n, ∑ p : Fin n, ∑ l₁ : Fin n, ∑ m : Fin n,
            ig k₁ p * (ig l₁ m * (f3 m i p * (∑ q : Fin n, (g1 l₁ j q - g0 l₁ j q) * cg q k₁)))))
      + (∑ k₁ : Fin n, ∑ p : Fin n,
          ig k₁ p * (∑ q : Fin n, (g1 j i q - g0 j i q) * f3 q p k₁)))
    + (∑ k₁ : Fin n, ∑ l : Fin n, ig k₁ l *
        ((-(∑ r : Fin n, (g0 l j r * f3 i r k₁ + g0 l k₁ r * f3 i j r + g0 i l r * f3 r j k₁
            + g0 i j r * f3 l r k₁ + g0 i k₁ r * f3 l j r)))
         + (-(∑ r : Fin n, (g0 l i r * f3 j r k₁ + g0 l k₁ r * f3 j i r + g0 j l r * f3 r i k₁
            + g0 j i r * f3 l r k₁ + g0 j k₁ r * f3 l i r)))
         - (-(∑ r : Fin n, (g0 j l r * f3 i r k₁ + g0 j k₁ r * f3 i l r + g0 i j r * f3 r l k₁
            + g0 i l r * f3 j r k₁ + g0 i k₁ r * f3 j l r)))))
    = ((∑ k : Fin n, cg k j *
          ((∑ a : Fin n, ∑ b : Fin n, dig i a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
           + ∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, dig i k l * (f3 a l b + f3 b l a - f3 l a b))))
      + ∑ k : Fin n, cg i k *
          ((∑ a : Fin n, ∑ b : Fin n, dig j a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
           + ∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, dig j k l * (f3 a l b + f3 b l a - f3 l a b))))
    + ((∑ k : Fin n, (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
          ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b))) * dg k i j)
      + (∑ k : Fin n, w1 k * f3 k i j)
      + (∑ k : Fin n, cg k j * (∑ a : Fin n, ∑ b : Fin n,
          ((-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 i p q * ig q b)) * (g1 a b k - gbg a b k)
           + ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
              (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 i p q * ig q l)) * gb a b l))))
      + (∑ k : Fin n, cg i k * (∑ a : Fin n, ∑ b : Fin n,
          ((-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 j p q * ig q b)) * (g1 a b k - gbg a b k)
           + ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
              (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 j p q * ig q l)) * gb a b l))))) := by
  have hgb2 := o1_hgb2 ig cg gb g1 hcol hcgs hga1
  have hdg2 := o1_hdg2 ig cg dg gb g1 hcol hcgs hgbdef hdgs hga1
  have hdig2 := o1_hdig2 ig cg dg gb dig g1 hcol higs hcgs hgbdef hdgs hga1 hdig
  have hT2 := o1_quadAC ig cg g1 g0 (fun m p => f3 i m p) hcol hcgs j
  have hT5 := o1_quadB ig cg g1 g0 (fun m p => f3 m j p) hcol hcgs i
  have hT7 := o1_quadAC ig cg g1 g0 (fun m p => f3 m j p) hcol hcgs i
  have hT8 := o1_quadAC ig cg g1 g0 (fun m p => f3 j m p) hcol hcgs i
  have hT11 := o1_quadB ig cg g1 g0 (fun m p => f3 m i p) hcol hcgs j
  have hT13 := o1_quadAC ig cg g1 g0 (fun m p => f3 m i p) hcol hcgs j
  have hT4 := o1_vf0exp ig g1 g0 f3 i j
  have hT10 := o1_vf0exp ig g1 g0 f3 j i
  have hT6 := (sum_sub_contract ig g1 g0 f3 j i).trans
    (congrArg₂ (· - ·) (sum_contract_swap ig f3 g1 hg1s j i) (sum_contract_swap ig f3 g0 hg0s j i))
  have hT12 := sum_sub_contract ig g1 g0 f3 i j
  have hT14 := (sum_sub_contract ig g1 g0 (fun p q k => f3 q p k) j i).trans
    (congrArg₂ (· - ·) (sum_contract_swap ig (fun p q k => f3 q p k) g1 hg1s j i) (sum_contract_swap ig (fun p q k => f3 q p k) g0 hg0s j i))
  have hTail := o1_tail ig g0 f3 higs hg0s hf3s i j
  have hFRsplit : ∀ u' v' : Fin n,
      (∑ k : Fin n, cg k v' *
        ((∑ a : Fin n, ∑ b : Fin n, dig u' a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
         + ∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, dig u' k l * (f3 a l b + f3 b l a - f3 l a b))))
      = (∑ k : Fin n, cg k v' * (∑ a : Fin n, ∑ b : Fin n, dig u' a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b))))
        + ∑ k : Fin n, cg k v' * (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, dig u' k l * (f3 a l b + f3 b l a - f3 l a b))) := by
    intro u' v'
    rw [show (∑ k : Fin n, cg k v' *
        ((∑ a : Fin n, ∑ b : Fin n, dig u' a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
         + ∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
            ∑ l : Fin n, dig u' k l * (f3 a l b + f3 b l a - f3 l a b))))
        = ∑ k : Fin n,
            (cg k v' * (∑ a : Fin n, ∑ b : Fin n, dig u' a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
             + cg k v' * (∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, dig u' k l * (f3 a l b + f3 b l a - f3 l a b)))) from
      Finset.sum_congr rfl (fun k _ => mul_add _ _ _)]
    rw [Finset.sum_add_distrib]
  have hCDsplit : ∀ u' v' : Fin n,
      (∑ k : Fin n, cg k v' * (∑ a : Fin n, ∑ b : Fin n,
        ((-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u' p q * ig q b)) * (g1 a b k - gbg a b k)
         + ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
            (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u' p q * ig q l)) * gb a b l))))
      = (∑ k : Fin n, cg k v' * (∑ a : Fin n, ∑ b : Fin n,
          (-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u' p q * ig q b)) * (g1 a b k - gbg a b k)))
        + ∑ k : Fin n, cg k v' * (∑ a : Fin n, ∑ b : Fin n,
            ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
              (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u' p q * ig q l)) * gb a b l)) := by
    intro u' v'
    rw [show (∑ k : Fin n, cg k v' * (∑ a : Fin n, ∑ b : Fin n,
        ((-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u' p q * ig q b)) * (g1 a b k - gbg a b k)
         + ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
            (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u' p q * ig q l)) * gb a b l))))
        = ∑ k : Fin n,
            (cg k v' * (∑ a : Fin n, ∑ b : Fin n,
              (-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u' p q * ig q b)) * (g1 a b k - gbg a b k))
             + cg k v' * (∑ a : Fin n, ∑ b : Fin n,
                ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
                  (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u' p q * ig q l)) * gb a b l))) from
      Finset.sum_congr rfl (fun k _ => by
        rw [show (∑ a : Fin n, ∑ b : Fin n,
            ((-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u' p q * ig q b)) * (g1 a b k - gbg a b k)
             + ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
                (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u' p q * ig q l)) * gb a b l)))
            = (∑ a : Fin n, ∑ b : Fin n,
                (-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 u' p q * ig q b)) * (g1 a b k - gbg a b k))
              + ∑ a : Fin n, ∑ b : Fin n,
                  ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
                    (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 u' p q * ig q l)) * gb a b l) from by
          simp only [Finset.sum_add_distrib]]
        rw [mul_add])]
    rw [Finset.sum_add_distrib]
  have hflipFR : (∑ k : Fin n, cg i k *
      ((∑ a : Fin n, ∑ b : Fin n, dig j a b * ((1 / 2 : ℝ) *
          ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
       + ∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
          ∑ l : Fin n, dig j k l * (f3 a l b + f3 b l a - f3 l a b))))
      = ∑ k : Fin n, cg k i *
          ((∑ a : Fin n, ∑ b : Fin n, dig j a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, ig k l * (f3 a l b + f3 b l a - f3 l a b)))
           + ∑ a : Fin n, ∑ b : Fin n, ig a b * ((1 / 2 : ℝ) *
              ∑ l : Fin n, dig j k l * (f3 a l b + f3 b l a - f3 l a b))) :=
    Finset.sum_congr rfl (fun k _ => by rw [hcgs i k])
  have hflipCD : (∑ k : Fin n, cg i k * (∑ a : Fin n, ∑ b : Fin n,
      ((-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 j p q * ig q b)) * (g1 a b k - gbg a b k)
       + ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
          (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 j p q * ig q l)) * gb a b l))))
      = ∑ k : Fin n, cg k i * (∑ a : Fin n, ∑ b : Fin n,
          ((-(∑ q : Fin n, ∑ p : Fin n, ig a p * f3 j p q * ig q b)) * (g1 a b k - gbg a b k)
           + ig a b * ((1 / 2 : ℝ) * ∑ l : Fin n,
              (-(∑ q : Fin n, ∑ p : Fin n, ig k p * f3 j p q * ig q l)) * gb a b l))) :=
    Finset.sum_congr rfl (fun k _ => by rw [hcgs i k])
  rw [hflipFR, hflipCD]
  rw [hFRsplit i j, hFRsplit j i, hCDsplit i j, hCDsplit j i]
  rw [o1_rf1a ig cg dig g1 f3 hcol higs hf3s hg1s hdig2 i j]
  rw [o1_rf1a ig cg dig g1 f3 hcol higs hf3s hg1s hdig2 j i]
  rw [o1_rf1b ig cg dig g1 f3 hcol higs hdig2 i j]
  rw [o1_rf1b ig cg dig g1 f3 hcol higs hdig2 j i]
  rw [o1_rlvf ig cg dg g1 f3 higs hcgs hg1s hdg2 i j]
  rw [o1_rq3 ig cg g1 gbg f3 higs hf3s i j]
  rw [o1_rq3 ig cg g1 gbg f3 higs hf3s j i]
  rw [o1_rg7 ig cg gb g1 f3 hcol higs hgb2 i j]
  rw [o1_rg7 ig cg gb g1 f3 hcol higs hgb2 j i]
  rw [sum_contract_swap ig f3 g1 hg1s j i, sum_contract_swap ig (fun p q k => f3 q p k) g1 hg1s j i]
  rw [hT2, hT5, hT7, hT8, hT11, hT13, hT4, hT10, hT6, hT12, hT14, hTail]
  ring

end O1Abstract

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_chartChristoffel_center (g : SmoothRiemannianMetric I M) (x : M)
    (a b k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g x a b k
      (extChartAt I x x)
    = (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x k l *
          DifferentialGeometry.Geometry.Connection.chartChristoffelBracket
            (I := I) g x a b l (extChartAt I x x) := by
  rw [DifferentialGeometry.Geometry.Connection.chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket
    (I := I) g x a b k
    (extChartAt I x x)]
  refine congrArg (HMul.hMul (1 / 2 : ℝ)) (Finset.sum_congr rfl (fun l _ => ?_))
  rw [DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramOnE_extChartAt_self (I := I) g x k l]

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_partial_chartInvGramOnE_center (g : SmoothRiemannianMetric I M) (x : M)
    (m a b : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I) g x a b)
        (extChartAt I x x)
    = -(∑ x' : Fin (Module.finrank ℝ E), ∑ y' : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x a x' * chartInvGramMatrix (I := I) g x x y' b *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) g x x' y')
              (extChartAt I x x)) := by
  rw [DifferentialGeometry.Geometry.Operator.partialDeriv_chartInvGramOnE_eq (I := I) g x
    (extChartAt I x x) m a b
    (extChartAt_target_subset_interior_of_boundaryless
      (I := I) x (mem_extChartAt_target x))]
  refine congrArg Neg.neg (Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun y' _ => ?_)))
  rw [DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramOnE_extChartAt_self (I := I) g x a x', DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramOnE_extChartAt_self (I := I) g x y'
    b]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieTerm_chartDeTurckVFComp_center (gA gB : SmoothRiemannianMetric I M) (x : M)
    (k : Fin (Module.finrank ℝ E)) :
    PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I) gA gB x k (extChartAt I x x)
    = ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) gA x x a b *
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gA x a b k
            (extChartAt I x x)
           - DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) gB x a b k
             (extChartAt I x x)) := by
  rw [PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp_def]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramOnE_extChartAt_self (I := I) gA x a b]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma lieTerm_o1raw_center_eq (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    PDE.DeTurck.DeTurckLinearization.lieDeTurckOrder1Raw (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j (extChartAt I x x)
    = ((∑ k : Fin (Module.finrank ℝ E), DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
      (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k j *
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b) (extChartAt I x x) * ((1 / 2 : ℝ) *
          ∑ l : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k l *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l b) (extChartAt I x x) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l a) (extChartAt I x x) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) (extChartAt I x x))))
         + ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix
           (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b * ((1 / 2 : ℝ) *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k l) (extChartAt I x x) *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l b) (extChartAt I x x) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l a) (extChartAt I x x) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) (extChartAt I x x)))))
      + ∑ k : Fin (Module.finrank ℝ E), DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
        (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i k *
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b) (extChartAt I x x) * ((1 / 2 : ℝ) *
          ∑ l : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k l *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l b) (extChartAt I x x) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l a) (extChartAt I x x) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) (extChartAt I x x))))
         + ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix
           (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b * ((1 / 2 : ℝ) *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k l) (extChartAt I x x) *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l b) (extChartAt I x x) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l a) (extChartAt I x x) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) (extChartAt I x x)))))
    + ((∑ k : Fin (Module.finrank ℝ E),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b * ((1 / 2 : ℝ) *
          ∑ l : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k l *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l b) (extChartAt I x x) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l a) (extChartAt I x x) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) (extChartAt I x x)))) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j) (extChartAt I x x))
      + (∑ k : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
        (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k (extChartAt I x x) *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) (extChartAt I x x))
      + (∑ k : Fin (Module.finrank ℝ E), DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
        (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k j *
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), chartInvGramMatrix
          (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a p *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q) (extChartAt I x x) *
          chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q b)) *
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x a b k
          (extChartAt I x x))
         + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
           ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), chartInvGramMatrix
              (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k p *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q) (extChartAt I x x) *
              chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l)) *
              DifferentialGeometry.Geometry.Connection.chartChristoffelBracket
                (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b
              l (extChartAt I x x)))))
      + (∑ k : Fin (Module.finrank ℝ E), DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
        (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i k *
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), chartInvGramMatrix
          (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a p *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q) (extChartAt I x x) *
          chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q b)) *
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x a b k
          (extChartAt I x x))
         + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
           ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), chartInvGramMatrix
              (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k p *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q) (extChartAt I x x) *
              chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l)) *
              DifferentialGeometry.Geometry.Connection.chartChristoffelBracket
                (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b
              l (extChartAt I x x)))))) := by
  unfold PDE.DeTurck.DeTurckLinearization.lieDeTurckOrder1Raw
    PDE.DeTurck.DeTurckLinearization.chartDeTurckCorrectionFirstOrderRemainderRaw
    PDE.DeTurck.DeTurckLinearization.order1PartRaw
    PDE.DeTurck.DeTurckLinearization.chartLinearizedDeTurckVFPrincipalRaw
    PDE.DeTurck.DeTurckLinearization.deTurckVFFirstOrderCorrectionDeriv1Raw
    PDE.DeTurck.DeTurckLinearization.chartDeTurckCorrectionGramDerivBlockRaw
    PDE.DeTurck.DeTurckLinearization.chartLinearizedChristoffelPrincipalRaw
  simp only [DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramOnE_extChartAt_self, DifferentialGeometry.PDE.DeTurck.DeTurckLinearization.chartGramOnE_extChartAt_self]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lieTerm_firstOrder_value_eq_order1Raw_add_tail (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 3 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
        ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j]
    = PDE.DeTurck.DeTurckLinearization.lieDeTurckOrder1Raw (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j (extChartAt I x x)
      + (((∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
        (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) *
        firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
        ![w, i, j])
      + ((∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![i, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![i, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j))))
        - (∑ w : Fin (Module.finrank ℝ E),
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix
          (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
          (extChartAt I x x))) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![i, j, w])
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, j, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁))))
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁]))
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, j, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))))
      + ((∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
        (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![j, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![j, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i))))
        - (∑ w : Fin (Module.finrank ℝ E),
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix
          (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
          (extChartAt I x x))) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![j, i, w])
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, i, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁))))
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
          (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁]))
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, i, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))))
      + (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![q, p, k₁])))
        - (∑ k₁ : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E), chartInvGramMatrix
          (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ l *
        ((-(∑ r : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l j r
          (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E)
          i (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x r k₁) (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l k₁ r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) i (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j r)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i l r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) r (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j k₁)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) l (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x r k₁)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i k₁ r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) l (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j r)
            (extChartAt I x x))))
         + (-(∑ r : Fin (Module.finrank ℝ E),
           (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l i r
           (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
           (E := E) j (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x r k₁)
           (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l k₁ r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) j (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i r)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j l r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) r (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i k₁)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) l (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x r k₁)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j k₁ r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) l (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i r)
            (extChartAt I x x))))
         - (-(∑ r : Fin (Module.finrank ℝ E),
           (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j l r
           (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
           (E := E) i (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x r k₁)
           (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j k₁ r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) i (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l r)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) r (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l k₁)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i l r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) j (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x r k₁)
            (extChartAt I x x)
          + DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i k₁ r
            (extChartAt I x x) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) j (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l r)
            (extChartAt I x x))))))) := by
  classical
  refine (lieTerm_firstOrder_value_realized (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' s x i j).trans ?_
  have hs1 : (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
    (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) * unitModel
    (I := I) (M := M) g₀ 3 (iteratedCovGrad (I := I) g₀ 0 2 1
    (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
    ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j]) =
    (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) *
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) w
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) (extChartAt I x x)) +
    (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) * firstOrderCovariantDerivativeCorrection
    (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![w, i, j]) := by
    rw [show (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
      (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) * unitModel
      (I := I) (M := M) g₀ 3 (iteratedCovGrad (I := I) g₀ 0 2 1
      (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
      ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j]) = ∑ w : Fin
      (Module.finrank ℝ E), (PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) w
      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) (extChartAt I x x) +
      PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x w (extChartAt I x x) * firstOrderCovariantDerivativeCorrection
      (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![w, i, j]) from
      Finset.sum_congr rfl (fun w _ => by
        rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x w i j]
        ring)]
    simp only [Finset.sum_add_distrib]
  have hs2 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![i, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![i, m, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
             (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i m p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs3 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![i, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![i, m, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁
             q (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q j)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i m p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs4 : (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
    (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w (extChartAt I x x) * unitModel (I := I)
    (M := M) g₀ 3 (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
    x ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w]) =
    (∑ w : Fin (Module.finrank ℝ E),
    (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
    (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
    (extChartAt I x x))) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j w) (extChartAt I x x)) +
    (∑ w : Fin (Module.finrank ℝ E),
    (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
    (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
    (extChartAt I x x))) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
    (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![i, j, w]) := by
    rw [show (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
      (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w (extChartAt I x x) * unitModel
      (I := I) (M := M) g₀ 3 (iteratedCovGrad (I := I) g₀ 0 2 1
      (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
      ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w]) = ∑ w : Fin
      (Module.finrank ℝ E), ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
      (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
      DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
      (extChartAt I x x))) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j w) (extChartAt I x x) +
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
      (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
      DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
      (extChartAt I x x))) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
      (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![i, j, w]) from
      Finset.sum_congr rfl (fun w _ => by
        rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j w,
          lieTerm_chartDeTurckVFComp_center (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w]
        ring)]
    simp only [Finset.sum_add_distrib]
  have hs5 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, j, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![m, j, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ i q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ i q
             (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m j p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs6 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])) =
          (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
          (E := E) p (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x q k₁)
          (extChartAt I x x))) + (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁])) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) p (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x q k₁)
            (extChartAt I x x))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
             (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁])) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => by
        rw [show (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])
            = ∑ q : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
              (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
              (E := E) p (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x q k₁)
              (extChartAt I x x) + (DifferentialGeometry.Geometry.Operator.chartChristoffel
              (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
              (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁]) from
          Finset.sum_congr rfl (fun q _ => by
            rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q k₁]
            ring)]
        rw [Finset.sum_add_distrib, mul_add]))]
    simp only [Finset.sum_add_distrib]
  have hs7 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, j, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![m, j, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
             (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m j p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs8 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![j, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![j, m, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ i q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ i q
             (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j m p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs9 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![j, m, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁ q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![j, m, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ l₁ q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x k₁ l₁
             q (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q i)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j m p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs10 : (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
    (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w (extChartAt I x x) * unitModel (I := I)
    (M := M) g₀ 3 (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
    x ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w]) =
    (∑ w : Fin (Module.finrank ℝ E),
    (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
    (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
    (extChartAt I x x))) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i w) (extChartAt I x x)) +
    (∑ w : Fin (Module.finrank ℝ E),
    (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
    (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
    (extChartAt I x x))) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
    (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![j, i, w]) := by
    rw [show (∑ w : Fin (Module.finrank ℝ E), PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp
      (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w (extChartAt I x x) * unitModel
      (I := I) (M := M) g₀ 3 (iteratedCovGrad (I := I) g₀ 0 2 1
      (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
      ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E w]) = ∑ w : Fin
      (Module.finrank ℝ E), ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
      (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
      DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
      (extChartAt I x x))) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i w) (extChartAt I x x) +
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b *
      (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b w (extChartAt I x x) -
      DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b w
      (extChartAt I x x))) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
      (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![j, i, w]) from
      Finset.sum_congr rfl (fun w _ => by
        rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x j i w,
          lieTerm_chartDeTurckVFComp_center (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x w]
        ring)]
    simp only [Finset.sum_add_distrib]
  have hs11 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, i, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![m, i, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k₁ j q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x k₁ j q
             (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q l₁)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m i p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs12 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])) =
          (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
          (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
          (E := E) p (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x q k₁)
          (extChartAt I x x))) + (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
          (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁])) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) p (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x q k₁)
            (extChartAt I x x))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
             (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁])) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => by
        rw [show (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])
            = ∑ q : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
              (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
              (E := E) p (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x q k₁)
              (extChartAt I x x) + (DifferentialGeometry.Geometry.Operator.chartChristoffel
              (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x i j q
              (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![p, q, k₁]) from
          Finset.sum_congr rfl (fun q _ => by
            rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q k₁]
            ring)]
        rw [Finset.sum_add_distrib, mul_add]))]
    simp only [Finset.sum_add_distrib]
  have hs13 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
    (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) =
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i p) (extChartAt I x x) *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) +
            (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
            (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x
          ![m, i, p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
      (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
          (unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p] *
          (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁))))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ l₁ : Fin
          (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i p) (extChartAt I x x) *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x l₁ m *
             (firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![m, i, p] *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l₁ j q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x l₁ j q
             (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x q k₁)))) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ =>
        Finset.sum_congr rfl (fun l₁ _ => Finset.sum_congr rfl (fun m _ => by
          rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x m i p]
          ring))))]
    simp only [Finset.sum_add_distrib]
  have hs14 : (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])) =
          (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
          (E := E) q (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p k₁)
          (extChartAt I x x))) + (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![q, p, k₁])) := by
    rw [show (∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
          (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁]))
        = ∑ k₁ : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
            (∑ q : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
            DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
            (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
            (E := E) q (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p k₁)
            (extChartAt I x x))
           + chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k₁ p *
             (∑ q : Fin (Module.finrank ℝ E),
             (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
             (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
             DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
             (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
             (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![q, p, k₁])) from
      Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun p _ => by
        rw [show (∑ q : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
          DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
          (extChartAt I x x)) * unitModel (I := I) (M := M) g₀ 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x
          ![DifferentialGeometry.Tensor.Coordinates.chartModelBasis E q, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E p, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k₁])
            = ∑ q : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
              (extChartAt I x x)) * DifferentialGeometry.Tensor.Coordinates.partialDeriv
              (E := E) q (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p k₁)
              (extChartAt I x x) + (DifferentialGeometry.Geometry.Operator.chartChristoffel
              (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j i q (extChartAt I x x) -
              DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x j i q
              (extChartAt I x x)) * firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) x ![q, p, k₁]) from
          Finset.sum_congr rfl (fun q _ => by
            rw [lieFirstOrder_covariantJet_chartComponent (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x q p k₁]
            ring)]
        rw [Finset.sum_add_distrib, mul_add]))]
    simp only [Finset.sum_add_distrib]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  rw [lieTerm_o1raw_center_eq (I := I) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' s x i j]
  have hcol' : ∀ l j' : Fin (Module.finrank ℝ E), (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k j' *
        chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k l) = if l = j'
          then (1 : ℝ) else 0 :=
    fun l j' => DifferentialGeometry.PDE.DeTurck.DeTurckLinearization.sum_chartGram_mul_chartInvGram_self (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x j' l
  have higs' : ∀ a b : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b = chartInvGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x b a :=
    fun a b => DifferentialGeometry.PDE.DeTurck.RicciLinearization.chartInvGramMatrix_self_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b
  have hcgs' : ∀ a b : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b =
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x b a :=
    fun a b => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b
  have hf3s' : ∀ d a b : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) (extChartAt I x x) =
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x b a) (extChartAt I x x) :=
    fun d a b => congrArg
      (fun F => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d F
        (extChartAt I x x))
      (DifferentialGeometry.PDE.DeTurck.RicciLinearization.realizedGramDeriv_symm (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b)
  have hg1s' : ∀ a b k : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k (extChartAt I x x) =
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x b a k (extChartAt I x x) :=
    fun a b k => DifferentialGeometry.Geometry.Operator.chartChristoffel_symm (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k (extChartAt I x x)
  have hg0s' : ∀ a b k : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b k
    (extChartAt I x x) = DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    g₀ x b a k (extChartAt I x x) :=
    fun a b k => DifferentialGeometry.Geometry.Operator.chartChristoffel_symm (I := I)
      g₀ x a b k (extChartAt I x x)
  have hgbdef' : ∀ a b l : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Connection.chartChristoffelBracket (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b l (extChartAt I x x)
      = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l b) (extChartAt I x x) +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l a) (extChartAt I x x) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b) (extChartAt I x x) :=
    fun a b l => rfl
  have hdgs' : ∀ m a b : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
    (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b) (extChartAt I x x) =
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
    (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x b a) (extChartAt I x x) :=
    fun m a b => congrArg
      (fun F => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m F
        (extChartAt I x x))
      (funext (fun y => DifferentialGeometry.Geometry.Operator.chartGramOnE_symm (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b y))
  have hga1' : ∀ a b k : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k (extChartAt I x x)
      = (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E), chartInvGramMatrix (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x k l *
          DifferentialGeometry.Geometry.Connection.chartChristoffelBracket (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b l (extChartAt I x x) :=
    fun a b k => lieTerm_chartChristoffel_center (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a
                   b k
  have hdig' : ∀ m a b : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
    (DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b) (extChartAt I x x)
      = -(∑ x' : Fin (Module.finrank ℝ E), ∑ y' : Fin (Module.finrank ℝ E), chartInvGramMatrix
        (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a x' * chartInvGramMatrix (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x y' b *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x' y') (extChartAt I x x)) :=
    fun m a b => lieTerm_partial_chartInvGramOnE_center (I := I)
                   (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x m a b
  have hM := O1Abstract.o1_master
    (fun a b => chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b)
    (fun a b => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x a b)
    (fun m a b => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b) (extChartAt I x x))
    (fun a b l => DifferentialGeometry.Geometry.Connection.chartChristoffelBracket
      (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
      a b l (extChartAt I x x))
    (fun m a b => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (DifferentialGeometry.Geometry.Operator.chartInvGramOnE (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b) (extChartAt I x x))
    (fun a b k => DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k (extChartAt I x x))
    (fun a b k => DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g₀ x a b
      k (extChartAt I x x))
    (fun a b k => DifferentialGeometry.Geometry.Operator.chartChristoffel (I := I) g_bg x a
      b k (extChartAt I x x))
    (fun d a b => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) (extChartAt I x x))
    (fun k => PDE.DeTurck.DeTurckLinearization.chartDeTurckVFComp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k (extChartAt I x x))
    hcol' higs' hcgs' hf3s' hg1s' hg0s' hgbdef' hdgs' hga1' hdig' i j
  linear_combination hM

omit [SigmaCompactSpace M] in
lemma lieTerm_chartSlope_center_value_eq_covariantJet
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x i j s
        (extChartAt I x x) =
      unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 2 2
            (deTurckLieCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
              + lieCorrectionZeroField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
            (iteratedCovGrad (I := I) g₀ 0 2 0 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
          + operatorFieldApply (I := I) (M := M) g₀ 3 2
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
            (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
          + operatorFieldApply (I := I) (M := M) g₀ 4 2
            (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j] := by
  classical
  have hy : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x (mem_extChartAt_target x)
  have hsplit := lieDeTurckChartSlope_eq_orderSplit (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' g_bg x i j s hy
  have h0 := lie0_order0_eq (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' g_bg s x i j
  have h1 := lieTerm_firstOrder_value_eq_order1Raw_add_tail (I := I) g₀ g_bg T T'
    hδ_lt hδ hδ'_lt hδ' s x i j
  have h2 := lieTerm_secondOrder_value_eq_principal_add_tail (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j
  refine hsplit.trans ?_
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add (I := I) g₀ 2 _ _ x, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add (I := I) g₀ 2 _ _ x,
    add_apply, add_apply]
  linear_combination -h0 - h1 - h2

end

end DifferentialGeometry.Analysis.Spectral

end
