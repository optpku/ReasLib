/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.RadiusFree
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)

noncomputable section

set_option autoImplicit false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open LieCorrectionZeroFiberOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
/-- Each moving trace is a parallel trace plus the contraction with one
inverse-metric difference. Thus only the top cell of the derivative grid
is needed for the moving term, at every rank and for every background. -/
theorem trace_grid_uniform
    (p : ℕ) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin (p + 2))) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i) x
            ((iteratedCovGrad (I := I) g₀ (p + 2) p i
              (reindexedPureTrace g₀ g₁ p σ)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 1),
            Combinatorics.antidiagonalTupleGrid
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) k := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ := invDiff_grid_uniform (I := I) (M := M) hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let S (i : ℕ) := if i = 0 then fr ^ (p + 1) else 0
  have hS (i : ℕ) : 0 ≤ S i := by unfold S; split <;> positivity
  let C (i : ℕ) := 2 * (fr ^ (p + 1) * CD i) + 2 * S i
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨C, fun i => by have hCDi := hCD_nn i; have hSi := hS i; unfold C; positivity, ?_⟩
  intro g₀ g₁ P htie δ hδ_le hδ_nonneg hbound σ i x
  let b : ℕ → ℝ := fun j =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)
  let G : ℝ := ∑ k ∈ Finset.range (i + 1),
    Combinatorics.antidiagonalTupleGrid b k
  have hb : ∀ j, 0 ≤ b j := fun j =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hG_one : (1 : ℝ) ≤ G := by
    calc
      (1 : ℝ) = Combinatorics.antidiagonalTupleGrid b 0 :=
        (Combinatorics.antidiagonalTupleGrid_zero b).symm
      _ ≤ G := Finset.single_le_sum
        (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)
        (Finset.mem_range.mpr (by omega))
  have hcell : Combinatorics.antidiagonalTupleGrid b i ≤ G :=
    Finset.single_le_sum (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hmove := (riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le g₀ g₁ p i x).trans
    (mul_le_mul_of_nonneg_left ((hCD g₀ g₁ P htie hδ_le hδ_nonneg hbound i x).trans
      (mul_le_mul_of_nonneg_left hcell (hCD_nn i))) (by positivity))
  rw [reindexedPureTrace, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (I := I) (M := M) g₀ (p + 2) p
      (pureTrace g₀ g₁ p) σ i x]
  rw [← sub_add_cancel (pureTrace g₀ g₁ p) (pureTrace g₀ g₀ p),
    iteratedCovGrad_add, SmoothCcTensor.toSection_add]
  refine le_trans (riemannianFiberNormSq_add_le g₀ (p + 2) (p + i) x _ _) ?_
  rw [riemannianFiberNormSq_iteratedCovGrad_pureTrace_self]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmove (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hS i) hG_one)
      (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  change 2 * (fr ^ (p + 1) * (CD i * G)) + 2 * (S i * G) = C i * G
  unfold C
  ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
