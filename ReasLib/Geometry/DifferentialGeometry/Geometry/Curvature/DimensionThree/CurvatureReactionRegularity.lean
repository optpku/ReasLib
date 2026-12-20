/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Topology.Algebra.Module.Kernel
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionAlgebra
import ReasLib.Analysis.Matrix.FrobeniusCoordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

open scoped ContDiff
namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

theorem curvatureOperatorReactionEndomorphism3_contDiff :
    ContDiff ℝ ∞ (fun A : W →L[ℝ] W =>
      LinearMap.toContinuousLinearMap (curvatureOperatorReactionEndomorphism3 A.toLinearMap)) := by
  let tr : (W →L[ℝ] W) →L[ℝ] ℝ :=
    ((LinearMap.trace ℝ W).comp LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap
  have htrace : ContDiff ℝ ∞ (fun A : W →L[ℝ] W => LinearMap.trace ℝ W A.toLinearMap) :=
    tr.contDiff
  have hsq : ContDiff ℝ ∞ (fun A : W →L[ℝ] W => A.comp A) :=
    contDiff_id.clm_comp contDiff_id
  have htrsq : ContDiff ℝ ∞ (fun A : W →L[ℝ] W =>
      LinearMap.trace ℝ W (A.toLinearMap.comp A.toLinearMap)) :=
    htrace.comp hsq
  have h := ((hsq.const_smul (2 : ℝ)).sub (htrace.smul contDiff_id)).add
    ((((htrace.pow 2).sub htrsq).div_const (2 : ℝ)).smul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : W →L[ℝ] W => ContinuousLinearMap.id ℝ W)))
  convert h using 1
  funext A
  ext x
  rfl

open scoped Matrix.Norms.Frobenius

/-- The coordinate reaction is the same polynomial on endomorphisms, transported
along the equivalence attached to a basis. -/
theorem curvatureOperatorReaction3_contDiff :
    ContDiff ℝ ∞ curvatureOperatorReaction3 := by
  let b := Pi.basisFun ℝ (Fin 3)
  let e := LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix b b)
  have h := (e.toContinuousLinearEquiv.contDiff.comp
    (curvatureOperatorReactionEndomorphism3_contDiff.comp e.symm.toContinuousLinearEquiv.contDiff))
  convert h using 1
  funext A
  change curvatureOperatorReaction3 A = LinearMap.toMatrix b b
    (curvatureOperatorReactionEndomorphism3 (e.symm A).toLinearMap)
  rw [curvatureOperatorReactionEndomorphism3_toMatrix]
  exact congrArg curvatureOperatorReaction3 (e.apply_symm_apply A).symm

def hamiltonIveyMatrixReactionEuclidean (A : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  Matrix.frobeniusEuclidean (hamiltonIveyMatrixReaction (Matrix.frobeniusEuclidean.symm A))

theorem hamiltonIveyMatrixReaction_contDiff : ContDiff ℝ ∞ hamiltonIveyMatrixReaction :=
  (contDiff_const : ContDiff ℝ ∞ (fun _ : Matrix (Fin 3) (Fin 3) ℝ => (2 : ℝ))).smul
    curvatureOperatorReaction3_contDiff

theorem hamiltonIveyMatrixReactionEuclidean_contDiff :
    ContDiff ℝ ∞ hamiltonIveyMatrixReactionEuclidean := by
  let e := (Matrix.frobeniusEuclidean (m := Fin 3) (n := Fin 3)).toContinuousLinearEquiv
  exact e.contDiff.comp (hamiltonIveyMatrixReaction_contDiff.comp e.symm.contDiff)

theorem hamiltonIveyMatrixReactionEuclidean_lipschitzOn_closedBall (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L hamiltonIveyMatrixReactionEuclidean
      (Metric.closedBall 0 R) :=
  hamiltonIveyMatrixReactionEuclidean_contDiff.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)

theorem curvatureOperatorReactionEndomorphism3_exists_lipschitzOn_closedBall
    (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun A : W →L[ℝ] W =>
        LinearMap.toContinuousLinearMap (curvatureOperatorReactionEndomorphism3 A.toLinearMap))
      (Metric.closedBall 0 R) :=
  curvatureOperatorReactionEndomorphism3_contDiff.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)

variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [FiniteDimensional ℝ W']

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
private theorem norm_arrowCongr
    (e : W ≃ₗᵢ[ℝ] W') (A : W →L[ℝ] W) :
    ‖e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv A‖ = ‖A‖ := by
  change ‖(e : W →L[ℝ] W').comp (A.comp (e.symm : W' →L[ℝ] W))‖ = ‖A‖
  simp only [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem curvatureOperatorReactionEndomorphism3_lipschitzOn_closedBall_of_linearIsometryEquiv
    (e : W ≃ₗᵢ[ℝ] W') {R : ℝ} {L : NNReal}
    (hL : LipschitzOnWith L
      (fun A : W' →L[ℝ] W' =>
        LinearMap.toContinuousLinearMap (curvatureOperatorReactionEndomorphism3 A.toLinearMap))
      (Metric.closedBall 0 R)) :
    LipschitzOnWith L
      (fun A : W →L[ℝ] W =>
        LinearMap.toContinuousLinearMap (curvatureOperatorReactionEndomorphism3 A.toLinearMap))
      (Metric.closedBall 0 R) := by
  let C := e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv
  let Q := fun A : W →L[ℝ] W =>
    LinearMap.toContinuousLinearMap (curvatureOperatorReactionEndomorphism3 A.toLinearMap)
  let Q' := fun A : W' →L[ℝ] W' =>
    LinearMap.toContinuousLinearMap (curvatureOperatorReactionEndomorphism3 A.toLinearMap)
  have hQ (A : W →L[ℝ] W) : C (Q A) = Q' (C A) := by
    apply ContinuousLinearMap.coe_injective
    change e.toLinearEquiv.conj (curvatureOperatorReactionEndomorphism3 A.toLinearMap) =
      curvatureOperatorReactionEndomorphism3 (e.toLinearEquiv.conj A.toLinearMap)
    exact (curvatureOperatorReactionEndomorphism3_conj e.toLinearEquiv A.toLinearMap).symm
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro A hA B hB
  have hAC : C A ∈ Metric.closedBall 0 R := by
    rw [mem_closedBall_zero_iff, norm_arrowCongr e]
    exact mem_closedBall_zero_iff.mp hA
  have hBC : C B ∈ Metric.closedBall 0 R := by
    rw [mem_closedBall_zero_iff, norm_arrowCongr e]
    exact mem_closedBall_zero_iff.mp hB
  have h := hL.dist_le_mul _ hAC _ hBC
  rw [dist_eq_norm, dist_eq_norm] at h ⊢
  calc
    ‖Q A - Q B‖ = ‖C (Q A - Q B)‖ := (norm_arrowCongr e _).symm
    _ = ‖Q' (C A) - Q' (C B)‖ := by rw [map_sub, hQ, hQ]
    _ ≤ (L : ℝ) * ‖C A - C B‖ := h
    _ = (L : ℝ) * ‖A - B‖ := by rw [← map_sub, norm_arrowCongr e]

theorem curvatureOperatorReactionEndomorphism3_exists_uniform_lipschitzOn_closedBall
    {ι : Type*} (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    (n : ℕ) (hdim : ∀ i, Module.finrank ℝ (V i) = n) (R : ℝ) :
    ∃ L : NNReal, ∀ i, LipschitzOnWith L
      (fun A : V i →L[ℝ] V i =>
        LinearMap.toContinuousLinearMap (curvatureOperatorReactionEndomorphism3 A.toLinearMap))
      (Metric.closedBall 0 R) := by
  obtain ⟨L, hL⟩ := curvatureOperatorReactionEndomorphism3_exists_lipschitzOn_closedBall
    (W := EuclideanSpace ℝ (Fin n)) R
  refine ⟨L, fun i => ?_⟩
  let basis : OrthonormalBasis (Fin n) ℝ (V i) :=
    (stdOrthonormalBasis ℝ (V i)).reindex (finCongr (hdim i))
  exact curvatureOperatorReactionEndomorphism3_lipschitzOn_closedBall_of_linearIsometryEquiv
    basis.repr hL

open Filter
open scoped Topology

theorem curvatureKernel_endpoint_of_rank_stable
    (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ)
    (hA : ContinuousWithinAt A (Set.Iio b) b)
    (hself : (A b).IsHermitian)
    (K : Submodule ℝ (Fin 3 → ℝ))
    (hfixed : ∀ᶠ t in 𝓝[<] b, LinearMap.ker (A t).mulVecLin = K)
    (hdim : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker (A b).mulVecLin))
    (hnull : ∀ᶠ t in 𝓝[<] b, LinearMap.ker (A t).mulVecLin ≤
      LinearMap.ker (hamiltonIveyMatrixReaction (A t)).mulVecLin) :
    K = LinearMap.ker (A b).mulVecLin ∧
      LinearMap.ker (A b).mulVecLin ≤
        LinearMap.ker (hamiltonIveyMatrixReaction (A b)).mulVecLin ∧
      ((A b).rank = 0 ∨ (A b).rank = 1 ∨ (A b).rank = 3) := by
  have hQ := hamiltonIveyMatrixReaction_contDiff.continuous.continuousAt.comp_continuousWithinAt hA
  obtain ⟨he, hn⟩ := LinearMap.ker_eq_and_le_of_tendsto
    (A := fun t => (A t).mulVecLin) (a := (A b).mulVecLin)
    (B := fun t => (hamiltonIveyMatrixReaction (A t)).mulVecLin)
    (b := (hamiltonIveyMatrixReaction (A b)).mulVecLin)
    (fun v => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto _).comp hA)
    (fun v => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto _).comp hQ)
    hfixed hdim hnull
  exact ⟨he, hn, curvatureOperator_rank_trichotomy_of_null_reaction (A b) hself hn⟩

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
