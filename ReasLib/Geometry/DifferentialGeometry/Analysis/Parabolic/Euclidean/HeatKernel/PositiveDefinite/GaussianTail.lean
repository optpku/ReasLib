/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.LIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open Filter Matrix MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev Eucl := EuclideanSpace Real n

private def standardGauss (y : Eucl (n := n)) : Real :=
  ((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
    Real.exp (-‖y‖ ^ 2)

omit [DecidableEq n] in
private theorem standardGauss_tail :
    Tendsto
      (fun R : ℝ ↦ ∫⁻ y : Eucl (n := n) in {y | R < ‖y‖},
        ENNReal.ofReal (standardGauss y)) atTop (𝓝 0) := by
  apply tendsto_setLIntegral_gt_atTop _ continuous_norm.measurable
  have h := (IsGaussianVolume.norm_sq (Eucl (n := n))).lintegral_normalized one_pos
  simpa only [standardGauss, finrank_euclideanSpace, div_one, neg_one_mul] using
    h.trans_ne ENNReal.one_ne_top

theorem gaussSPDTail_eq
    (A : Matrix n n Real) (hA : A.PosDef) (R : Real) :
    (∫⁻ x : Eucl (n := n) in
        {x | R < Real.sqrt
          (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))},
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.sqrt A.det *
            Real.exp (-inner Real x
              (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) =
      ∫⁻ y : Eucl (n := n) in {y | R < ‖y‖},
        ENNReal.ofReal
          (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
            Real.exp (-‖y‖ ^ 2)) ∂volume := by
  let L := spdSqrtEquiv A hA
  let s : Set (Eucl (n := n)) := {y | R < ‖y‖}
  have hset :
      {x : Eucl (n := n) | R < Real.sqrt
        (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))} =
        L ⁻¹' s := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, s]
    rw [← spdSqrt_norm_sq A hA, Real.sqrt_sq (norm_nonneg (L x))]
  have he := volume.setLIntegral_eq_det_mul_comp_continuousLinearEquiv L s
    (fun y ↦ ENNReal.ofReal (standardGauss y))
  erw [spdSqrt_det A hA, abs_of_nonneg (Real.sqrt_nonneg _)] at he
  refine Eq.trans ?_ he.symm
  rw [hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← spdSqrt_norm_sq A hA]
  unfold standardGauss
  congr 1
  ring

theorem gaussianPosDef_uniform_tail (eps : ENNReal) (heps : 0 < eps) :
    ∃ R : Real, 0 ≤ R ∧ ∀ (A : Matrix n n Real), A.PosDef →
      (∫⁻ x : Eucl (n := n) in
          {x | R < Real.sqrt
            (inner Real x (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))},
          ENNReal.ofReal
            (((Real.pi : Real) ^ ((Fintype.card n : Real) / 2))⁻¹ *
              Real.sqrt A.det *
              Real.exp (-inner Real x
                (Matrix.toEuclideanCLM (n := n) (𝕜 := Real) A x))) ∂volume) ≤ eps := by
  have hevent := (tendsto_order.1 (standardGauss_tail (n := n))).2 eps heps
  obtain ⟨R₀, hR₀⟩ := hevent.exists_forall_of_atTop
  let R := max 0 R₀
  refine ⟨R, le_max_left _ _, ?_⟩
  intro A hA
  rw [gaussSPDTail_eq A hA R]
  exact (hR₀ R (le_max_right 0 R₀)).le

end DifferentialGeometry.Analysis.Parabolic.Euclidean
