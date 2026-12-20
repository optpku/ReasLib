/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.GridIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.UniformBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.BoundedFactorProductGrid
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (metricCauchySchwarzBound ccTensorBilinSymm smoothCcTensorBilinForm ccTensorBilin_apply
  ccTensorModel ccTensorMultilinear ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply
  ccTensorBilinSymm_symm)
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma tangentLinearMapToModel_sub_apply
    (x : M) (A B : TangentSpace I x →L[ℝ] TangentSpace I x) (v : E) :
    tangentLinearMapToModel (A - B) v =
      tangentLinearMapToModel A v - tangentLinearMapToModel B v := by
  rw [tangentLinearMapToModel_apply, sub_apply, map_sub]
  rfl
end CurvatureCoefficientDifferenceJetTower

open CurvatureCoefficientDifferenceJetTower

def ricEndoRaisedField (g : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun := fun x : M => ricEndoRaisedFib (I := I) g x
  contMDiff_toFun := ricEndoRaisedFib_contMDiff (I := I) g

abbrev ricciEndomorphismField (g : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ricEndoRaisedField (I := I) (M := M) g

def ricEndoBackgroundDifferenceField (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ricEndoRaisedField (I := I) (M := M) g₁ - ricEndoRaisedField (I := I) (M := M) g₀

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
lemma ricEndoBackgroundDifferenceField_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁ x =
      ricEndoRaisedFib (I := I) g₁ x - ricEndoRaisedFib (I := I) g₀ x := by
  rw [ricEndoBackgroundDifferenceField]
  rw [show ((ricEndoRaisedField (I := I) (M := M) g₁ -
        ricEndoRaisedField (I := I) (M := M) g₀) x) =
      ricEndoRaisedField (I := I) (M := M) g₁ x -
        ricEndoRaisedField (I := I) (M := M) g₀ x from by
    rw [ContMDiffSection.coe_sub]; rfl]
  rfl

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
lemma curvCoeffSlot_zero_backgroundDifference_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 0 -
        ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 0 =
      slotInsertEndoCc (I := I) (M := M) g₀ 1
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 0 -
        ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 0).toSection x) =
      (ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 0).toSection x -
        (ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 0).toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply]
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  simp only [Tensor0SSpace.toModel_sub, sub_apply]
  rw [show ((ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 0).toSection x) D =
      ricciOrderZeroCurvCoeffFibSlot (I := I) g₁ 0 x D from rfl]
  rw [show ((ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 0).toSection x) D =
      ricciOrderZeroCurvCoeffFibSlot (I := I) g₀ 0 x D from rfl]
  rw [ricciOrderZeroCurvCoeffFibSlot_toModel, ricciOrderZeroCurvCoeffFibSlot_toModel]
  rw [show ((slotInsertEndoCc (I := I) (M := M) g₀ 1
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)).toSection x) D =
      slotInsertEndomorphism (I := I) (M := M) 2 0 x
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁ x) D from rfl]
  rw [slotInsertEndomorphism_apply_eval]
  rw [ricEndoBackgroundDifferenceField_apply (I := I) (M := M) g₀ g₁ x]
  rw [tangentLinearMapToModel_sub_apply (I := I) x,
    ContinuousMultilinearMap.map_update_sub]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
lemma curvCoeffSlot_one_backgroundDifference_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 1 -
        ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 1 =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 1
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
        (Equiv.swap (0 : Fin 2) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 1 -
        ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 1).toSection x) =
      (ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 1).toSection x -
        (ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 1).toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply]
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  simp only [Tensor0SSpace.toModel_sub, sub_apply]
  rw [show ((ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 1).toSection x) D =
      ricciOrderZeroCurvCoeffFibSlot (I := I) g₁ 1 x D from rfl]
  rw [show ((ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₀ 1).toSection x) D =
      ricciOrderZeroCurvCoeffFibSlot (I := I) g₀ 1 x D from rfl]
  rw [ricciOrderZeroCurvCoeffFibSlot_toModel, ricciOrderZeroCurvCoeffFibSlot_toModel]
  rw [show ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 1
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
        (Equiv.swap (0 : Fin 2) 1)).toSection x) D =
      reindexCoefficientInputSlotsFiber (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) D
      from rfl]
  rw [reindexCoefficientInputSlotsFiber_apply]
  rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply, slotInsertEndoCc_toSection,
    slotInsertEndomorphism_apply_eval, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i : Fin 2 =>
        Function.update (fun i : Fin 2 => m ((Equiv.swap (0 : Fin 2) 1) i)) 0
          (tangentLinearMapToModel
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁ x)
              (m ((Equiv.swap (0 : Fin 2) 1) 0))) ((Equiv.swap (0 : Fin 2) 1) i)) =
      Function.update m 1
        (tangentLinearMapToModel
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁ x) (m 1)) from by
    funext j
    fin_cases j <;>
      simp [Function.update]]
  rw [ricEndoBackgroundDifferenceField_apply (I := I) (M := M) g₀ g₁ x]
  rw [tangentLinearMapToModel_sub_apply (I := I) x,
    ContinuousMultilinearMap.map_update_sub]

end CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciOrderZeroCurvCoeff_backgroundDifference_decomp
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀ =
      slotInsertEndoCc (I := I) (M := M) g₀ 1
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁) +
        reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
            (slotInsertEndoCc (I := I) (M := M) g₀ 1
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
          (Equiv.swap (0 : Fin 2) 1) := by
  rw [← curvCoeffSlot_one_backgroundDifference_eq (I := I) (M := M) g₀ g₁,
    ← curvCoeffSlot_zero_backgroundDifference_eq (I := I) (M := M) g₀ g₁,
    ricciOrderZeroCurvCoeff, ricciOrderZeroCurvCoeff]
  abel

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem curvDiffGrid_productTerm_integral_le
    (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    {R : ℝ} (hR : 0 ≤ R)
    (i : ℕ) (hi1 : 1 ≤ i)
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ)
    (hΛsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (P.toSection x) ≤ Λ ^ 2)
    (hNi : ‖iteratedCovGrad (I := I) g₀ 0 2 i P‖ ≤ R)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hGNP : ∀ j : ℕ, 0 < j → j < i →
      (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) ^ ((i : ℝ) / (j : ℝ))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i : ℝ)) ≤
        C * Λ ^ (2 * (1 - (j : ℝ) / (i : ℝ))) * R ^ (2 * (j : ℝ) / (i : ℝ)))
    (n : ℕ) (hn_le : n ≤ i) (e : Fin n → ℕ) (he : ∑ m, e m = i) :
    MeasureTheory.Integrable
        (fun x => ∏ m : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (i : ℝ) * (max Λ (max R (max C 1))) ^ (7 * i) := by
  obtain ⟨hint, hb⟩ := DifferentialGeometry.Integral.Connection.grid_prod_int_le_max
    g₀ P hR i hi1 hΛ_nn hΛsup hNi hC_nn hGNP n hn_le e he
  have hA : 1 ≤ max Λ (max R (max C 1)) :=
    (le_max_right C 1).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨hint, hb.trans ((pow_le_pow_right₀ hA (show 3 * i ≤ 7 * i by omega)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hA) _) (by exact_mod_cast hi1)))⟩

theorem curvDiffGrid_integral_ballUniform_window
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a + 2 →
          MeasureTheory.Integrable
              (fun x => ∑ n ∈ Finset.range (i + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
              (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
            (∫ x, ∑ n ∈ Finset.range (i + 1),
                  ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                    ∏ m : Fin n,
                      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ K i := by
  exact DifferentialGeometry.Integral.Connection.grid_integral_ballUniform g₀ a ha_super hR le_rfl

def tGridCount (j : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (j + 1), ((Finset.Nat.antidiagonalTuple n j).card : ℝ)

lemma tGridCount_nonneg (j : ℕ) : 0 ≤ tGridCount j :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma antidiagonalTupleGrid_mul_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j k : ℕ) :
    Combinatorics.antidiagonalTupleGrid b j * Combinatorics.antidiagonalTupleGrid b k ≤
      (tGridCount j * tGridCount k) * Combinatorics.antidiagonalTupleGrid b (j + k) := by
  classical
  have hpair : ∀ n ∈ Finset.range (j + 1), ∀ e ∈ Finset.Nat.antidiagonalTuple n j,
      ∀ n' ∈ Finset.range (k + 1), ∀ e' ∈ Finset.Nat.antidiagonalTuple n' k,
      (∏ m : Fin n, b (e m)) * (∏ m : Fin n', b (e' m)) ≤
        Combinatorics.antidiagonalTupleGrid b (j + k) := by
    intro n hn e he n' hn' e' he'
    have happend : (∏ m : Fin n, b (e m)) * (∏ m : Fin n', b (e' m)) =
        ∏ m : Fin (n + n'), b (Fin.append e e' m) := by
      rw [Fin.prod_univ_add]
      congr 1
      · exact Finset.prod_congr rfl (fun m _ => by rw [Fin.append_left])
      · exact Finset.prod_congr rfl (fun m _ => by rw [Fin.append_right])
    rw [happend]
    have hmem : Fin.append e e' ∈ Finset.Nat.antidiagonalTuple (n + n') (j + k) := by
      rw [Finset.Nat.mem_antidiagonalTuple] at he he' ⊢
      rw [Fin.sum_univ_add]
      have h1 : (∑ m : Fin n, Fin.append e e' (Fin.castAdd n' m)) = j := by
        rw [← he]
        exact Finset.sum_congr rfl (fun m _ => by rw [Fin.append_left])
      have h2 : (∑ m : Fin n', Fin.append e e' (Fin.natAdd n m)) = k := by
        rw [← he']
        exact Finset.sum_congr rfl (fun m _ => by rw [Fin.append_right])
      rw [h1, h2]
    have hnn' : n + n' < j + k + 1 := by
      rw [Finset.mem_range] at hn hn'
      omega
    exact DifferentialGeometry.Combinatorics.prodTerm_le_antidiagonalTupleGrid b hb (j + k) (n + n') hnn' _ hmem
  calc Combinatorics.antidiagonalTupleGrid b j * Combinatorics.antidiagonalTupleGrid b k
      = ∑ n ∈ Finset.range (j + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n j,
          ((∏ m : Fin n, b (e m)) * Combinatorics.antidiagonalTupleGrid b k) := by
        rw [Combinatorics.antidiagonalTupleGrid, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun n _ => by rw [Finset.sum_mul])
    _ ≤ ∑ n ∈ Finset.range (j + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n j,
          (tGridCount k * Combinatorics.antidiagonalTupleGrid b (j + k)) := by
        refine Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun e he => ?_))
        calc (∏ m : Fin n, b (e m)) * Combinatorics.antidiagonalTupleGrid b k
            = ∑ n' ∈ Finset.range (k + 1), ∑ e' ∈ Finset.Nat.antidiagonalTuple n' k,
                ((∏ m : Fin n, b (e m)) * ∏ m : Fin n', b (e' m)) := by
              rw [Combinatorics.antidiagonalTupleGrid, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun n' _ => by rw [Finset.mul_sum])
          _ ≤ ∑ n' ∈ Finset.range (k + 1), ∑ e' ∈ Finset.Nat.antidiagonalTuple n' k,
                Combinatorics.antidiagonalTupleGrid b (j + k) := by
              refine Finset.sum_le_sum (fun n' hn' => Finset.sum_le_sum (fun e' he' => ?_))
              exact hpair n hn e he n' hn' e' he'
          _ = tGridCount k * Combinatorics.antidiagonalTupleGrid b (j + k) := by
              rw [tGridCount, Finset.sum_mul]
              exact Finset.sum_congr rfl (fun n' _ => by
                rw [Finset.sum_const, nsmul_eq_mul])
    _ = ∑ n ∈ Finset.range (j + 1), ((Finset.Nat.antidiagonalTuple n j).card : ℝ) *
          (tGridCount k * Combinatorics.antidiagonalTupleGrid b (j + k)) := by
        exact Finset.sum_congr rfl (fun n _ => by rw [Finset.sum_const, nsmul_eq_mul])
    _ = (tGridCount j * tGridCount k) * Combinatorics.antidiagonalTupleGrid b (j + k) := by
        rw [show (tGridCount j * tGridCount k) * Combinatorics.antidiagonalTupleGrid b (j + k) =
            tGridCount j * (tGridCount k * Combinatorics.antidiagonalTupleGrid b (j + k)) from by
          ring]
        rw [show tGridCount j = ∑ n ∈ Finset.range (j + 1),
            ((Finset.Nat.antidiagonalTuple n j).card : ℝ) from rfl]
        rw [Finset.sum_mul]

def tWindow (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i + 3), Combinatorics.antidiagonalTupleGrid b k

lemma tWindow_nonneg (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ) : 0 ≤ tWindow b i :=
  Finset.sum_nonneg (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)

lemma antidiagonalTupleGrid_le_tWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    {k i : ℕ} (hk : k < i + 3) :
    Combinatorics.antidiagonalTupleGrid b k ≤ tWindow b i :=
  Finset.single_le_sum (fun k' _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k')
    (Finset.mem_range.mpr hk)

lemma tWindow_mono (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {i i' : ℕ} (h : i ≤ i') :
    tWindow b i ≤ tWindow b i' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (show i + 3 ≤ i' + 3 by omega)) ?_
  intro k _ _
  exact Combinatorics.antidiagonalTupleGrid_nonneg b hb k

lemma one_le_tWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ) : 1 ≤ tWindow b i := by
  rw [← Combinatorics.antidiagonalTupleGrid_zero b]
  exact antidiagonalTupleGrid_le_tWindow b hb (by omega)

def tWindowMulConst (j l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 3), tGridCount k * tGridCount l

lemma tWindowMulConst_nonneg (j l : ℕ) : 0 ≤ tWindowMulConst j l :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (tGridCount_nonneg k) (tGridCount_nonneg l))

lemma tWindow_mul_antidiagonalTupleGrid_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j l : ℕ) :
    tWindow b j * Combinatorics.antidiagonalTupleGrid b l ≤
      tWindowMulConst j l * tWindow b (j + l) := by
  calc tWindow b j * Combinatorics.antidiagonalTupleGrid b l
      = ∑ k ∈ Finset.range (j + 3),
          Combinatorics.antidiagonalTupleGrid b k * Combinatorics.antidiagonalTupleGrid b l := by
        rw [tWindow, Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (j + 3), (tGridCount k * tGridCount l) * tWindow b (j + l) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        refine le_trans (antidiagonalTupleGrid_mul_le b hb k l) ?_
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (tGridCount_nonneg k) (tGridCount_nonneg l))
        refine antidiagonalTupleGrid_le_tWindow b hb ?_
        rw [Finset.mem_range] at hk
        omega
    _ = tWindowMulConst j l * tWindow b (j + l) := by
        rw [tWindowMulConst, ← Finset.sum_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma tWindow_eq_tripleSum (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (i : ℕ) :
    tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i =
      ∑ k ∈ Finset.range (i + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma antidiagonalTupleGrid_eq_doubleSum (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (l : ℕ) :
    Combinatorics.antidiagonalTupleGrid
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) l =
      ∑ n ∈ Finset.range (l + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n l,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem exists_backgroundJet_riemannianFiberNormSq_bound (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ) (S : SmoothCcTensor g₀ r s) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x
        ((iteratedCovGrad (I := I) g₀ r s i S).toSection x) ≤ c i := by
  have h : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + i) x
        ((iteratedCovGrad (I := I) g₀ r s i S).toSection x) ≤ c := fun i =>
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ r (s + i)
      (iteratedCovGrad (I := I) g₀ r s i S)
  choose c hc0 hcb using h
  exact ⟨c, hc0, hcb⟩

end CurvatureCoefficientDifferenceJetTower

section MixedSharpRicci

def ricMixedSharpEndoFib (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => metricSharp (I := I) g₀ x (ricciTensor (I := I) g₁ x v).toLinearMap
      map_add' := fun v v' => by
        have h : (ricciTensor (I := I) g₁ x (v + v')).toLinearMap =
            (ricciTensor (I := I) g₁ x v).toLinearMap +
              (ricciTensor (I := I) g₁ x v').toLinearMap := by
          ext w
          simp [map_add]
        rw [show metricSharp (I := I) g₀ x (ricciTensor (I := I) g₁ x (v + v')).toLinearMap =
            (metricFlatMap (I := I) g₀ x).symm
              (ricciTensor (I := I) g₁ x (v + v')).toLinearMap from rfl,
          h, map_add]
        rfl
      map_smul' := fun c v => by
        have h : (ricciTensor (I := I) g₁ x (c • v)).toLinearMap =
            c • (ricciTensor (I := I) g₁ x v).toLinearMap := by
          ext w
          simp [map_smul]
        rw [show metricSharp (I := I) g₀ x (ricciTensor (I := I) g₁ x (c • v)).toLinearMap =
            (metricFlatMap (I := I) g₀ x).symm
              (ricciTensor (I := I) g₁ x (c • v)).toLinearMap from rfl,
          h, map_smul]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma ricMixedSharpEndoFib_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v =
      metricSharp (I := I) g₀ x (ricciTensor (I := I) g₁ x v).toLinearMap := by
  rw [ricMixedSharpEndoFib]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricMixedSharpEndoFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y) x
        (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x)) := by
  apply contMDiff_continuousLinearMap_section_of_apply (I := I) (M := M)
    (F₂ := E) (V₂ := fun y : M => TangentSpace I y)
    (φ := fun x : M => ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x)
  intro Y
  have hcv : ∀ (α : M) (j : Fin (Module.finrank ℝ E)),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => (ricciTensor (I := I) g₁ b (Y b)).toLinearMap
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
        (chartAt H α).source := by
    intro α j
    have hRic : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) b
          (ricciTensor (I := I) g₁ b)) :=
      ricciTensor_contMDiff (I := I) g₁
    have hBasis : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α j)
        (trivializationAt E (TangentSpace I) α).baseSet :=
      DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α j
    have happ : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun b : M => (⟨b,
            ricciTensor (I := I) g₁ b (Y b) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)⟩ :
            TotalSpace ℝ (Bundle.Trivial M ℝ)))
        (trivializationAt E (TangentSpace I) α).baseSet :=
      ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (b := id) hRic.contMDiffOn Y.contMDiff.contMDiffOn hBasis
    have hbase_eq :
        (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
      trivializationAt_baseSet_eq_chartAt_source (I := I) α
    rw [hbase_eq] at happ
    intro b hb
    have hpb := happ b hb
    rw [Bundle.contMDiffWithinAt_totalSpace] at hpb
    exact hpb.2
  have hsmooth := metricSharp_contMDiff_total (I := I) g₀
    (cv := fun b : M => (ricciTensor (I := I) g₁ b (Y b)).toLinearMap) hcv
  refine hsmooth.congr ?_
  intro x
  change TotalSpace.mk' E x
      (metricSharp (I := I) g₀ x (ricciTensor (I := I) g₁ x (Y x)).toLinearMap) =
    TotalSpace.mk' E x (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x (Y x))
  rw [ricMixedSharpEndoFib_apply]

def ricMixedSharpEndoField (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun := fun x : M => ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x
  contMDiff_toFun := ricMixedSharpEndoFib_contMDiff (I := I) (M := M) g₀ g₁

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
lemma ricMixedSharpEndoField_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    ricMixedSharpEndoField (I := I) (M := M) g₀ g₁ x =
      ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x := rfl

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
lemma ricEndoRaisedFib_eq_mixed_add_gInvDiffRaised
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    ricEndoRaisedFib (I := I) g₁ x v =
      ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v +
        metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
          (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v) := by
  rw [metricComparisonDifferenceEndomorphism_apply]
  have hcollapse : ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v +
      (inverseMetricSharpFib (I := I) g₁ x
          (g0FlatCLM (I := I) g₀ x (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v)) -
        ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v) =
      inverseMetricSharpFib (I := I) g₁ x
        (g0FlatCLM (I := I) g₀ x (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v)) := by
    abel
  rw [hcollapse]
  rw [inverseMetricSharpFib_g0FlatCLM_eq_metricSharp (I := I) g₀ g₁ x
    (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v)]
  have hβ : (g₀.inner x (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v)).toLinearMap =
      (ricciTensor (I := I) g₁ x v).toLinearMap := by
    ext w
    rw [show ((g₀.inner x (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v)).toLinearMap) w =
        g₀.inner x (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x v) w from rfl]
    rw [ricMixedSharpEndoFib_apply]
    exact inner_metricSharp (I := I) g₀ x (ricciTensor (I := I) g₁ x v).toLinearMap w
  rw [hβ, ricEndoRaisedFib_apply]

end CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem slotInsertEndoCc_zero_ricEndoBackgroundDifference_telescope
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁) =
      (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
        slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoRaisedField (I := I) (M := M) g₀)) +
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
        slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoRaisedField (I := I) (M := M) g₀)) +
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection) x) =
      ((slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁)).toSection x -
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoRaisedField (I := I) (M := M) g₀)).toSection x) +
      (ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x from by
    rw [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub]
    rfl]
  apply ContinuousLinearMap.ext
  intro A
  rw [add_apply, sub_apply]
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  simp only [Tensor0SSpace.toModel_add, Tensor0SSpace.toModel_sub,
    add_apply, sub_apply]
  rw [show ((slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)).toSection x) A =
      slotInsertEndomorphism (I := I) (M := M) 1 0 x
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁ x) A from rfl]
  rw [show ((slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁)).toSection x) A =
      slotInsertEndomorphism (I := I) (M := M) 1 0 x
        (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x) A from rfl]
  rw [show ((slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricEndoRaisedField (I := I) (M := M) g₀)).toSection x) A =
      slotInsertEndomorphism (I := I) (M := M) 1 0 x
        (ricEndoRaisedFib (I := I) g₀ x) A from rfl]
  rw [show ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) A =
      slotInsertEndomorphism (I := I) (M := M) 1 0 x
        (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x)
        (slotInsertEndomorphism (I := I) (M := M) 1 0 x
          (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x) A) from rfl]
  rw [slotInsertEndomorphism_apply_eval, slotInsertEndomorphism_apply_eval,
    slotInsertEndomorphism_apply_eval, slotInsertEndomorphism_apply_eval,
    slotInsertEndomorphism_apply_eval]
  rw [Function.update_self, Function.update_idem]
  rw [ricEndoBackgroundDifferenceField_apply (I := I) (M := M) g₀ g₁ x]
  rw [tangentLinearMapToModel_sub_apply (I := I) x,
    ContinuousMultilinearMap.map_update_sub]
  have hraised : tangentLinearMapToModel (ricEndoRaisedFib (I := I) g₁ x) (m 0) =
      tangentLinearMapToModel (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x) (m 0) +
        tangentLinearMapToModel (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x)
          (tangentLinearMapToModel
            (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x) (m 0)) := by
    simpa only [tangentLinearMapToModel_apply, map_add,
      ContinuousLinearEquiv.symm_apply_apply] using
        congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (ricEndoRaisedFib_eq_mixed_add_gInvDiffRaised (I := I) (M := M) g₀ g₁ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
  rw [hraised]
  rw [ContinuousMultilinearMap.map_update_add]
  ring

end MixedSharpRicci

end Spectral
end Analysis
end DifferentialGeometry

end
