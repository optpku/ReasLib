/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.FiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Curvature.RiemannTensor
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.UnitEvaluation
import Mathlib.Topology.Order.Compact

open DifferentialGeometry.TensorMetric
  (dualTensorFrameRS fiberNormSqSummand riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_single_term_bound
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (x : M) {n : ℕ} (e : Fin n → TangentSpace I x),
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        ∀ (i j : Fin n) (J : Fin t → Fin n),
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
              (dualTensorFrameRS g x 0 t e default J)) ≤ K :=
  exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_single_term_bound_of_leviCivitaGNormBound
    (I := I) (M := M) g t

omit [SigmaCompactSpace M] in
theorem exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_const
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) {n : ℕ} (e : Fin n → TangentSpace I x),
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin t → Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 t x
              (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
                (dualTensorFrameRS g x 0 t e default J))) ≤ C := by
  classical
  obtain ⟨K, hK_nonneg, hK_term⟩ :=
    exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_single_term_bound (I := I) (M := M) g t
  set d : ℕ := Module.finrank ℝ E with hd_def
  refine ⟨(d : ℝ) ^ (t + 2) * K, ?_, ?_⟩
  · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) hK_nonneg
  intro x n e horth
  have hn_le_d : n ≤ d := by
    let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
    have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
      g.toRiemannianMetric.continuousAt x
    have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
        RCLike.re (cd.inner v v) < 1} :=
      g.toRiemannianMetric.isVonNBounded x
    let nag : NormedAddCommGroup (TangentSpace I x) :=
      cd.toNormedAddCommGroupOfTopology hc hbnd
    let ips : InnerProductSpace ℝ (TangentSpace I x) :=
      InnerProductSpace.ofCoreOfTopology cd hc hbnd
    have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g.inner x u v :=
      fun u v => rfl
    have horthonormal : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro i j; rw [hinner_eq (e i) (e j)]; exact horth i j
    have hcard := horthonormal.linearIndependent.fintype_card_le_finrank
    have hcardE : Module.finrank ℝ (TangentSpace I x) = d := rfl
    rw [hcardE] at hcard
    simpa using hcard
  have hsum_le_const :
      (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin t → Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
              (dualTensorFrameRS g x 0 t e default J))) ≤
        ∑ _i : Fin n, ∑ _j : Fin n, ∑ _J : Fin t → Fin n, K := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine Finset.sum_le_sum (fun J _ => ?_)
    exact hK_term x e horth i j J
  refine le_trans hsum_le_const ?_
  have hconst_eq :
      (∑ _i : Fin n, ∑ _j : Fin n, ∑ _J : Fin t → Fin n, K) = (n : ℝ) ^ (t + 2) * K := by
    rw [Finset.sum_const, Finset.sum_const, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hconst_eq]
  refine mul_le_mul_of_nonneg_right ?_ hK_nonneg
  exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le_d) (t + 2)

omit [SigmaCompactSpace M] in
theorem exists_continuous_riemannOp_tensorCovS_frameEnergy_bound
    (g : SmoothRiemannianMetric I M) (t : ℕ) :
    ∃ Ccurv : M → ℝ, Continuous Ccurv ∧ (∀ x : M, 0 ≤ Ccurv x) ∧
      ∀ (x : M) {n : ℕ} (e : Fin n → TangentSpace I x),
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        (∀ S : TensorRSSpace 0 t I x,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x S =
            ∑ K : Fin 0 → Fin n, ∑ J : Fin t → Fin n,
              fiberNormSqSummand (I := I) (M := M) g x 0 t S n e K J) →
        ∀ T : TensorRSSpace 0 t I x,
          (∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 t x
                (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j) T)) ≤
            Ccurv x * riemannianFiberNormSq (I := I) (M := M) g 0 t x T := by
  classical
  obtain ⟨C, hC_nonneg, hC_bound⟩ :=
    exists_uniform_riemannOp_tensorCovS_dualFrameEnergy_const (I := I) (M := M) g t
  refine ⟨fun _ => C, continuous_const, fun _ => hC_nonneg, ?_⟩
  intro x n e horth hrepr T
  have hCx_le_C :
      (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin t → Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 t x
            (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j)
              (dualTensorFrameRS g x 0 t e default J))) ≤ C :=
    hC_bound x e horth
  have hriemannianFiberNormSq_nonneg : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 t x T :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 t x T
  have h := sum_riemannianFiberNormSq_riemannOpRS_le_Cx g x 0 t e horth hrepr T
  simp only [Fintype.sum_unique] at h
  exact h.trans (mul_le_mul_of_nonneg_right hCx_le_C hriemannianFiberNormSq_nonneg)

end Elliptic
end Analysis
end DifferentialGeometry

end
