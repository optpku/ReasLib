/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets

/-!
# An L² estimate for jets of an operator field applied to a tensor

Integrate the pointwise product estimate over the manifold. A derivative of order
`i` on the operator leaves at most `j - i` derivatives on the input tensor.
The bounds on the operator can be chosen uniformly over a parameter family.
-/

open Manifold MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem operatorFieldApplication_jet_l2Sq_le
    (g : SmoothRiemannianMetric I M) (b c j : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b) (K : ℕ → ℝ)
    (hK : ∀ i, i ≤ j → 0 ≤ K i)
    (hΦ : ∀ i, i ≤ j → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ K i) :
    ‖iteratedCovGrad (I := I) g 0 c j
        (operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1), K i *
          ∑ l ∈ Finset.range (j + 1 - i),
            ‖iteratedCovGrad (I := I) g 0 b l W‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let X (l : ℕ) := iteratedCovGrad g 0 b l W
  let R (l : ℕ) (x : M) := riemannianFiberNormSq g 0 (b + l) x ((X l).toSection x)
  let F (i : ℕ) (x : M) := K i * ∑ l ∈ Finset.range (j + 1 - i), R l x
  have hR (l : ℕ) : Integrable (R l) μ :=
    integrable_riemannianFiberNormSq_toSection g 0 (b + l) (X l)
  have hF (i : ℕ) : Integrable (F i) μ :=
    (integrable_finsetSum (Finset.range (j + 1 - i)) (fun l _ => hR l)).const_mul (K i)
  refine (normSq_le_integral_of_pointwise_fiberNormSq_le_rs g 0 (c + j)
    (iteratedCovGrad g 0 c j (operatorFieldApply g b c Φ W))
    (fun x => diagonalGridGrowthFactor (E := E) j * ∑ i ∈ Finset.range (j + 1), F i x)
    ((integrable_finsetSum (Finset.range (j + 1)) (fun i _ => hF i)).const_mul _) ?_).trans_eq ?_
  · intro x
    refine (riemannianFiberNormSq_iteratedCovGrad_comp_diagonalProductGrid_le
      g j 0 b c Φ W x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg (E := E) j)
    refine Finset.sum_le_sum fun i hi => ?_
    have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_le_mul (hΦ i hij x) le_rfl
      (Finset.sum_nonneg fun l _ => riemannianFiberNormSq_nonneg g 0 (b + l) x _) (hK i hij)
  · rw [integral_const_mul, integral_finsetSum (Finset.range (j + 1)) (fun i _ => hF i)]
    apply congrArg (fun z : ℝ => diagonalGridGrowthFactor (E := E) j * z)
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [F]
    rw [integral_const_mul, integral_finsetSum (Finset.range (j + 1 - i)) (fun l _ => hR l)]
    exact congrArg (fun z : ℝ => K i * z) (Finset.sum_congr rfl fun l _ =>
      (norm_sq_eq_integral_riemannianFiberNormSq (X l)).symm)

end DifferentialGeometry.Analysis.Sobolev
