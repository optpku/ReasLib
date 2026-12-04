module

public import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.InnerProductSpace.NormAlongLine
import ReasLib.Analysis.Matrix.InverseQuadratic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

/-!
# Dogleg and double-dogleg paths

The dogleg joins zero to the Cauchy point and then to the Newton step.
The double-dogleg inserts a scaled Newton step between the Cauchy point
and the full Newton step.

For a positive-definite Hessian approximation, the ordinary dogleg step
norm is nondecreasing. With the double-dogleg scaling between its curvature
ratio and one, the step norm is nondecreasing through the scaled Newton
step, and the quadratic model is nonincreasing along the entire path.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

variable {n : ℕ}

namespace TrustRegionSubproblem

/-- For an invertible Hessian approximation `B_k`, the dogleg Newton step is `-B_k⁻¹ g_k`. -/
def newtonStep
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) :
    EuclideanSpace ℝ (Fin n) :=
  -(Matrix.toEuclideanLin
    (@Invertible.invOf _ _ _ P.hessianApprox h_hessianApprox_isUnit.invertible) P.gradient)

/-- The dogleg path `s(τ)` first follows the ray from `0` to the trust-region Cauchy point and
then follows the segment from the Cauchy point to the Newton step. The standard parameter
interval is `τ ∈ [0, 2]`, with the breakpoint at `τ = 1`. -/
def doglegPath
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (τ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if _ : τ ≤ 1 then
    τ • P.cauchyPoint
  else
    P.cauchyPoint + (τ - 1) • (P.newtonStep h_hessianApprox_isUnit - P.cauchyPoint)

/-- On the first dogleg segment `τ ≤ 1`, the path is the ray
from `0` to the Cauchy point. -/
theorem doglegPath_eq_smul_cauchyPoint_of_le_one
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (τ : ℝ)
    (hτ : τ ≤ 1) :
    P.doglegPath h_hessianApprox_isUnit τ = τ • P.cauchyPoint := by
  -- This unwraps only the first branch of the dogleg path.
  simp [doglegPath, hτ]

/-- On the second dogleg segment `1 < τ`, the path is the
affine segment from the Cauchy point to the Newton step. -/
theorem doglegPath_eq_cauchyPoint_add_smul_of_one_lt
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (τ : ℝ)
    (hτ : 1 < τ) :
    P.doglegPath h_hessianApprox_isUnit τ =
      P.cauchyPoint + (τ - 1) • (P.newtonStep h_hessianApprox_isUnit - P.cauchyPoint) := by
  -- This unwraps only the second branch of the dogleg path.
  simp [doglegPath, not_le_of_gt hτ]

/-- The coordinates of the Newton step are the negative inverse-Hessian matrix-vector
product `-B_k⁻¹ g_k`. -/
theorem ofLp_newtonStep_eq_neg_mulVec_inv
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) :
    (P.newtonStep h_hessianApprox_isUnit).ofLp =
      -((P.hessianApprox⁻¹).mulVec P.gradient.ofLp) := by
  rw [newtonStep, WithLp.ofLp_neg, Matrix.ofLp_toLpLin 2 2, Matrix.toLin'_apply,
    @Matrix.invOf_eq_nonsing_inv _ _ _ _ _ P.hessianApprox h_hessianApprox_isUnit.invertible]

/-- If the direction from `x` to `y` has nonnegative coordinate dot product with `x`,
the norm along the ray `x + t • (y - x)` is nondecreasing for `t ≥ 0`. -/
theorem norm_add_smul_sub_monotoneOn_of_inner_nonneg
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : 0 ≤ dotProduct x.ofLp (y - x).ofLp) :
    MonotoneOn (fun t : ℝ ↦ ‖x + t • (y - x)‖) (Set.Ici (0 : ℝ)) := by
  apply InnerProductSpace.norm_add_smul_monotoneOn_of_inner_nonneg
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hxy

/-- The positive-definite Hessian bilinear form yields the
estimate `‖g_k‖^4 ≤ (g_kᵀ B_k g_k) (g_kᵀ B_k⁻¹ g_k)`. -/
theorem gradientNormFourth_le_gradientCurvature_mul_inverseQuadratic
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) :
    ‖P.gradient‖ ^ (4 : ℕ) ≤
      P.gradientCurvature *
        dotProduct P.gradient.ofLp ((P.hessianApprox⁻¹).mulVec P.gradient.ofLp) := by
  let g : Fin n → ℝ := P.gradient.ofLp
  have hnorm_sq : ‖P.gradient‖ ^ (2 : ℕ) = dotProduct g g := by
    -- Normalize the Euclidean norm square to the coordinate dot product once.
    simpa [g, dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq P.gradient)
  have hcoord :=
    h_hessianApprox_posDef.dotProduct_self_sq_le_mulVec_mulVec_inv g
  -- The remaining wrapper only rewrites the trust-region notation to the coordinate estimate.
  calc
    ‖P.gradient‖ ^ (4 : ℕ) = (‖P.gradient‖ ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
    _ = (dotProduct g g) ^ (2 : ℕ) := by rw [hnorm_sq]
    _ ≤
        dotProduct g (P.hessianApprox.mulVec g) *
          dotProduct g ((P.hessianApprox⁻¹).mulVec g) := hcoord
    _ =
        P.gradientCurvature *
          dotProduct P.gradient.ofLp ((P.hessianApprox⁻¹).mulVec P.gradient.ofLp) := by
      simp [TrustRegionSubproblem.gradientCurvature, g]

/-- On the positive-definite dogleg segment from the Cauchy
point to the Newton step, the initial direction points outward from the Cauchy point. -/
private theorem inner_cauchyPoint_newtonStep_sub_nonneg
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) :
    0 ≤ dotProduct P.cauchyPoint.ofLp
      ((P.newtonStep h_hessianApprox_posDef.isUnit - P.cauchyPoint).ofLp) := by
  by_cases h_grad : P.gradient = 0
  · have hcauchy : P.cauchyPoint = 0 := by
      -- In the degenerate zero-gradient case, the Cauchy point vanishes.
      rw [P.cauchyPoint_eq, P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad, smul_zero]
    have hnewton : P.newtonStep h_hessianApprox_posDef.isUnit = 0 := by
      -- The Newton step also vanishes because it is linear in the gradient.
      rw [newtonStep, h_grad]
      simp
    simp [hcauchy, hnewton]
  · let α : ℝ := P.cauchyPointScale * P.radius / ‖P.gradient‖
    let invQuad : ℝ :=
      dotProduct P.gradient.ofLp ((P.hessianApprox⁻¹).mulVec P.gradient.ofLp)
    let gDot : ℝ := dotProduct P.gradient.ofLp P.gradient.ofLp
    have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
    have h_grad_ofLp : P.gradient.ofLp ≠ 0 := by
      intro hzero
      exact h_grad ((WithLp.ofLp_eq_zero (x := P.gradient)).mp hzero)
    have hcurv_pos : 0 < P.gradientCurvature := by
      -- Positive definiteness makes the curvature strictly positive away from `g = 0`.
      simpa [TrustRegionSubproblem.gradientCurvature] using
        h_hessianApprox_posDef.dotProduct_mulVec_pos h_grad_ofLp
    have hcauchy :
        P.cauchyPoint = -(α : ℝ) • P.gradient := by
      -- Use the upstream closed form of the Cauchy point on the gradient ray.
      simpa [α] using P.cauchyPoint_eq_of_ne_zero h_grad
    have hscale_eq :
        P.cauchyPointScale =
          min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 := by
      exact P.cauchyPointScale_eq_min_of_pos_curvature hcurv_pos
    have hα_nonneg : 0 ≤ α :=
      div_nonneg (mul_nonneg P.cauchyPointScale_nonneg P.radius_pos.le) hnorm_pos.le
    have hgDot_eq : gDot = ‖P.gradient‖ ^ (2 : ℕ) := by
      -- The gradient self-dot-product is the Euclidean norm square.
      simpa [gDot, dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq P.gradient).symm
    have hgDot_nonneg : 0 ≤ gDot := by
      rw [hgDot_eq]
      positivity
    have hscale_upper :
        P.cauchyPointScale ≤
          (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature) := by
      rw [hscale_eq]
      exact min_le_left _ _
    have hα_le :
        α ≤ gDot / P.gradientCurvature := by
      -- The Cauchy-point truncation gives the sharp bound `α ≤ ‖g‖² / (gᵀBg)`.
      have hscale_mul :=
        (le_div_iff₀ (mul_pos P.radius_pos hcurv_pos)).mp hscale_upper
      rw [hgDot_eq]
      apply (le_div_iff₀ hcurv_pos).mpr
      dsimp only [α]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hnorm_pos).mpr
      calc
        P.cauchyPointScale * P.radius * P.gradientCurvature =
            P.cauchyPointScale * (P.radius * P.gradientCurvature) := mul_assoc _ _ _
        _ ≤ ‖P.gradient‖ ^ 3 := hscale_mul
        _ = ‖P.gradient‖ ^ 2 * ‖P.gradient‖ := by rw [pow_succ]
    have hquartic_div :
        gDot ^ (2 : ℕ) / P.gradientCurvature ≤ invQuad := by
      -- The inverse-Hessian estimate converts the quartic norm bound into a lower bound on
      -- `gᵀ B⁻¹ g`.
      have hquartic := P.gradientNormFourth_le_gradientCurvature_mul_inverseQuadratic
        h_hessianApprox_posDef
      have hdiv : ‖P.gradient‖ ^ (4 : ℕ) / P.gradientCurvature ≤ invQuad := by
        exact (div_le_iff₀ hcurv_pos).2
          (by simpa [invQuad, mul_comm, mul_left_comm, mul_assoc] using hquartic)
      have hgDot_sq : gDot ^ (2 : ℕ) = ‖P.gradient‖ ^ (4 : ℕ) := by
        rw [hgDot_eq]
        ring
      simpa [hgDot_sq] using hdiv
    have hα_self_le_inv : α * gDot ≤ invQuad := by
      -- Combine the Cauchy-point truncation bound with the quartic inverse-Hessian bound.
      calc
        α * gDot ≤ (gDot / P.gradientCurvature) * gDot :=
          mul_le_mul_of_nonneg_right hα_le hgDot_nonneg
        _ = gDot ^ 2 / P.gradientCurvature := by rw [div_mul_eq_mul_div, ← sq]
        _ ≤ invQuad := hquartic_div
    -- Expand both steps in coordinates and collect the scalar factors.
    rw [WithLp.ofLp_sub, P.ofLp_newtonStep_eq_neg_mulVec_inv, hcauchy, WithLp.ofLp_smul,
      dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_neg]
    change 0 ≤ -α • (-invQuad) - -α • (-α • gDot)
    simp only [smul_eq_mul]
    calc
      0 ≤ α * (invQuad - α * gDot) := mul_nonneg hα_nonneg (sub_nonneg.mpr hα_self_le_inv)
      _ = _ := by ring

/-- For the dogleg path `s(τ)` constructed from the trust-region Cauchy
point and the Newton step of a positive-definite quadratic model, the norm `‖s(τ)‖` is nondecreasing
along the path on the standard parameter interval `τ ∈ [0, 2]`. -/
theorem norm_doglegPath_monotoneOn
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) :
    MonotoneOn (fun τ : ℝ ↦ ‖P.doglegPath h_hessianApprox_posDef.isUnit τ‖)
      (Set.Icc (0 : ℝ) 2) := by
  intro a ha b hb hab
  by_cases hb_one : b ≤ 1
  · have ha_one : a ≤ 1 := le_trans hab hb_one
    -- On the first leg the dogleg path is just a ray through the Cauchy point.
    have hray : ‖a • P.cauchyPoint‖ ≤ ‖b • P.cauchyPoint‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1]
      exact mul_le_mul_of_nonneg_right hab (norm_nonneg P.cauchyPoint)
    simpa [P.doglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_posDef.isUnit a ha_one,
      P.doglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_posDef.isUnit b hb_one] using hray
  · have hb_one_lt : 1 < b := lt_of_not_ge hb_one
    by_cases ha_one : a ≤ 1
    · have ha_to_cauchy : ‖P.doglegPath h_hessianApprox_posDef.isUnit a‖ ≤ ‖P.cauchyPoint‖ := by
        -- The first leg reaches the Cauchy point monotonically at `τ = 1`.
        have hray : ‖a • P.cauchyPoint‖ ≤ ‖P.cauchyPoint‖ := by
          rw [norm_smul, Real.norm_of_nonneg ha.1]
          simpa using mul_le_mul_of_nonneg_right ha_one (norm_nonneg P.cauchyPoint)
        simpa [P.doglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_posDef.isUnit a ha_one]
          using hray
      have hsecond :
          ‖P.cauchyPoint‖ ≤ ‖P.doglegPath h_hessianApprox_posDef.isUnit b‖ := by
        have hmono :=
          norm_add_smul_sub_monotoneOn_of_inner_nonneg
            (x := P.cauchyPoint)
            (y := P.newtonStep h_hessianApprox_posDef.isUnit)
            (P.inner_cauchyPoint_newtonStep_sub_nonneg h_hessianApprox_posDef)
        have hzero : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by
          simp
        have hb_shift : b - 1 ∈ Set.Ici (0 : ℝ) := by
          simpa [Set.mem_Ici] using sub_nonneg.mpr hb_one_lt.le
        have hb_shift_nonneg : (0 : ℝ) ≤ b - 1 := by
          linarith
        have hseg := hmono hzero hb_shift hb_shift_nonneg
        rw [P.doglegPath_eq_cauchyPoint_add_smul_of_one_lt h_hessianApprox_posDef.isUnit b
          hb_one_lt]
        simpa using hseg
      exact le_trans ha_to_cauchy hsecond
    · have ha_one_lt : 1 < a := lt_of_not_ge ha_one
      have hmono :=
        norm_add_smul_sub_monotoneOn_of_inner_nonneg
          (x := P.cauchyPoint)
          (y := P.newtonStep h_hessianApprox_posDef.isUnit)
          (P.inner_cauchyPoint_newtonStep_sub_nonneg h_hessianApprox_posDef)
      have ha_shift : a - 1 ∈ Set.Ici (0 : ℝ) := by
        simpa [Set.mem_Ici] using sub_nonneg.mpr ha_one_lt.le
      have hb_shift : b - 1 ∈ Set.Ici (0 : ℝ) := by
        simpa [Set.mem_Ici] using sub_nonneg.mpr hb_one_lt.le
      have hab_shift : a - 1 ≤ b - 1 := by
        linarith
      have hseg := hmono ha_shift hb_shift hab_shift
      -- On the second leg we reuse the generic monotonicity of segment norms.
      change ‖P.doglegPath h_hessianApprox_posDef.isUnit a‖ ≤
        ‖P.doglegPath h_hessianApprox_posDef.isUnit b‖
      rw [P.doglegPath_eq_cauchyPoint_add_smul_of_one_lt h_hessianApprox_posDef.isUnit a ha_one_lt,
        P.doglegPath_eq_cauchyPoint_add_smul_of_one_lt h_hessianApprox_posDef.isUnit b hb_one_lt]
      exact hseg

/-- The double-dogleg ratio is
`γ = ‖g_k‖^4 / ((g_kᵀ B_k g_k) (g_kᵀ B_k⁻¹ g_k))` for an invertible Hessian approximation.
Since `s_k^N = -B_k⁻¹ g_k`, the second denominator factor is `-g_kᵀ s_k^N`.
The denominator is positive when `B_k` is positive definite and `g_k ≠ 0`. -/
def doubleDoglegGamma
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) : ℝ :=
  let sN := P.newtonStep h_hessianApprox_isUnit
  (‖P.gradient‖ ^ (4 : ℕ)) / (P.gradientCurvature * (-dotProduct P.gradient.ofLp sN.ofLp))

/-- For an invertible Hessian approximation, the intermediate Newton step on the
double-dogleg path is `η s_k^N` for any real scaling `η`. -/
def doubleDoglegIntermediateNewtonStep
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  η • P.newtonStep h_hessianApprox_isUnit

/-- For an invertible Hessian approximation, the double-dogleg path passes through
`0`, the Cauchy point `s_k^c`, the scaled Newton step `η s_k^N`, and the Newton step
`s_k^N` at `τ = 0, 1, 2, 3` respectively. Its first and last affine pieces extend
to all `τ ≤ 1` and `2 < τ` respectively. -/
def doubleDoglegPath
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox)
    (η : ℝ) (τ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let sN := P.newtonStep h_hessianApprox_isUnit
  let sη := η • sN
  if _ : τ ≤ 1 then
    τ • P.cauchyPoint
  else if _ : τ ≤ 2 then
    P.cauchyPoint + (τ - 1) • (sη - P.cauchyPoint)
  else
    sη + (τ - 2) • (sN - sη)

/-- For `τ ≤ 1`, the first piece of the double-dogleg path scales the Cauchy point
by `τ`, with the ray from zero corresponding to `0 ≤ τ`. -/
theorem doubleDoglegPath_eq_smul_cauchyPoint_of_le_one
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ : τ ≤ 1) :
    P.doubleDoglegPath h_hessianApprox_isUnit η τ = τ • P.cauchyPoint := by
  simp [doubleDoglegPath, hτ]

/-- For `1 < τ ≤ 2`, the double-dogleg path follows the segment from the Cauchy
point to the intermediate Newton step `η s_k^N`. -/
theorem doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ₁ : 1 < τ) (hτ₂ : τ ≤ 2) :
    P.doubleDoglegPath h_hessianApprox_isUnit η τ =
      P.cauchyPoint + (τ - 1) •
        (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η - P.cauchyPoint) := by
  simp [doubleDoglegPath, doubleDoglegIntermediateNewtonStep, hτ₂, not_le_of_gt hτ₁]

/-- For `2 < τ`, the double-dogleg path follows the affine line from `η s_k^N`
toward `s_k^N`, passing through the Newton step at `τ = 3`. -/
theorem doubleDoglegPath_eq_intermediateNewtonStep_add_smul_of_two_lt
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ : 2 < τ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η τ =
      P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η +
        (τ - 2) •
          (P.newtonStep h_hessianApprox_isUnit -
            P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η) := by
  have hτ₁ : 1 < τ := lt_trans one_lt_two hτ
  simp [doubleDoglegPath, doubleDoglegIntermediateNewtonStep, not_le_of_gt hτ, not_le_of_gt hτ₁]

/-- At `η = 1`, the double-dogleg path agrees with the dogleg path for every
`τ ≤ 2`, including the standard interval `[0, 2]`. -/
theorem doubleDoglegPath_eq_doglegPath_of_le_two
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) {τ : ℝ}
    (hτ : τ ≤ 2) :
    P.doubleDoglegPath h_hessianApprox_isUnit 1 τ = P.doglegPath h_hessianApprox_isUnit τ := by
  by_cases hτ₁ : τ ≤ 1
  · simp [doubleDoglegPath, doglegPath, hτ₁]
  · simp [doubleDoglegPath, doglegPath, hτ₁, hτ]

/-- With unit scaling, the intermediate Newton step equals the Newton step. -/
@[simp] theorem doubleDoglegIntermediateNewtonStep_one
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) :
    P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit 1 =
      P.newtonStep h_hessianApprox_isUnit := by
  simp [doubleDoglegIntermediateNewtonStep]

/-- For every scaling, the double-dogleg path starts at zero at `τ = 0`. -/
@[simp] theorem doubleDoglegPath_zero
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 0 = 0 := by
  simpa using P.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_isUnit η 0
    zero_le_one

/-- For every scaling, the double-dogleg path reaches the Cauchy point at `τ = 1`. -/
@[simp] theorem doubleDoglegPath_one
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 1 = P.cauchyPoint := by
  simpa using P.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_isUnit η 1
    le_rfl

/-- At `τ = 2`, the double-dogleg path reaches the scaled Newton step. -/
@[simp] theorem doubleDoglegPath_two
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 2 =
      P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η := by
  have hpath :
      P.cauchyPoint + ((2 : ℝ) - 1) •
          (η • P.newtonStep h_hessianApprox_isUnit - P.cauchyPoint) =
        P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η := by
    calc
      P.cauchyPoint + ((2 : ℝ) - 1) •
          (η • P.newtonStep h_hessianApprox_isUnit - P.cauchyPoint)
          = P.cauchyPoint + (η • P.newtonStep h_hessianApprox_isUnit - P.cauchyPoint) := by
            norm_num
      _ = η • P.newtonStep h_hessianApprox_isUnit := by
        abel
      _ = P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η := by
        simp [doubleDoglegIntermediateNewtonStep]
  simpa [doubleDoglegPath, doubleDoglegIntermediateNewtonStep, not_le_of_gt one_lt_two] using hpath

/-- For every scaling, the double-dogleg path reaches the Newton step at `τ = 3`. -/
@[simp] theorem doubleDoglegPath_three
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 3 = P.newtonStep h_hessianApprox_isUnit := by
  have h23 : (2 : ℝ) < 3 := by
    norm_num
  have h13 : (1 : ℝ) < 3 := by
    norm_num
  have hpath :
      η • P.newtonStep h_hessianApprox_isUnit +
          ((3 : ℝ) - 2) •
            (P.newtonStep h_hessianApprox_isUnit - η • P.newtonStep h_hessianApprox_isUnit) =
        P.newtonStep h_hessianApprox_isUnit := by
    calc
      η • P.newtonStep h_hessianApprox_isUnit +
          ((3 : ℝ) - 2) •
            (P.newtonStep h_hessianApprox_isUnit - η • P.newtonStep h_hessianApprox_isUnit)
          =
        η • P.newtonStep h_hessianApprox_isUnit +
          (P.newtonStep h_hessianApprox_isUnit - η • P.newtonStep h_hessianApprox_isUnit) := by
            norm_num
      _ = P.newtonStep h_hessianApprox_isUnit := by
        abel
  simpa [doubleDoglegPath, not_le_of_gt h13, not_le_of_gt h23] using hpath


/-- If the double-dogleg scaling is at least `γ` for a positive-definite Hessian, the
displacement from the Cauchy point to the scaled Newton step has nonnegative dot
product with the Cauchy point. -/
theorem inner_cauchyPoint_intermediateNewtonStep_sub_nonneg
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η) :
    0 ≤ dotProduct P.cauchyPoint.ofLp
      ((P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
          P.cauchyPoint).ofLp) := by
  by_cases h_grad : P.gradient = 0
  · have hcauchy : P.cauchyPoint = 0 := by
      -- In the degenerate zero-gradient case, the Cauchy point vanishes.
      rw [P.cauchyPoint_eq, P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad, smul_zero]
    have hnewton : P.newtonStep h_hessianApprox_posDef.isUnit = 0 := by
      -- The Newton step also vanishes because it is linear in the gradient.
      rw [newtonStep, h_grad]
      simp
    simp [doubleDoglegIntermediateNewtonStep, hcauchy, hnewton]
  · let α : ℝ := P.cauchyPointScale * P.radius / ‖P.gradient‖
    let invQuad : ℝ :=
      dotProduct P.gradient.ofLp ((P.hessianApprox⁻¹).mulVec P.gradient.ofLp)
    let gDot : ℝ := dotProduct P.gradient.ofLp P.gradient.ofLp
    have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
    have h_grad_ofLp : P.gradient.ofLp ≠ 0 := by
      intro hzero
      exact h_grad ((WithLp.ofLp_eq_zero (x := P.gradient)).mp hzero)
    have hcurv_pos : 0 < P.gradientCurvature := by
      -- Positive definiteness makes the curvature strictly positive away from `g = 0`.
      simpa [TrustRegionSubproblem.gradientCurvature] using
        h_hessianApprox_posDef.dotProduct_mulVec_pos h_grad_ofLp
    have hcauchy :
        P.cauchyPoint = -(α : ℝ) • P.gradient := by
      -- Use the upstream closed form of the Cauchy point on the gradient ray.
      simpa [α] using P.cauchyPoint_eq_of_ne_zero h_grad
    have hscale_eq :
        P.cauchyPointScale =
          min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 := by
      exact P.cauchyPointScale_eq_min_of_pos_curvature hcurv_pos
    have hα_nonneg : 0 ≤ α :=
      div_nonneg (mul_nonneg P.cauchyPointScale_nonneg P.radius_pos.le) hnorm_pos.le
    have hgDot_eq : gDot = ‖P.gradient‖ ^ (2 : ℕ) := by
      -- The gradient self-dot-product is the Euclidean norm square.
      simpa [gDot, dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq P.gradient).symm
    have hgDot_nonneg : 0 ≤ gDot := by
      rw [hgDot_eq]
      positivity
    have hscale_upper :
        P.cauchyPointScale ≤
          (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature) := by
      rw [hscale_eq]
      exact min_le_left _ _
    have hα_le :
        α ≤ gDot / P.gradientCurvature := by
      -- The Cauchy-point truncation gives the sharp bound `α ≤ ‖g‖² / (gᵀBg)`.
      have hscale_mul :=
        (le_div_iff₀ (mul_pos P.radius_pos hcurv_pos)).mp hscale_upper
      rw [hgDot_eq]
      apply (le_div_iff₀ hcurv_pos).mpr
      dsimp only [α]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hnorm_pos).mpr
      calc
        P.cauchyPointScale * P.radius * P.gradientCurvature =
            P.cauchyPointScale * (P.radius * P.gradientCurvature) := mul_assoc _ _ _
        _ ≤ ‖P.gradient‖ ^ 3 := hscale_mul
        _ = ‖P.gradient‖ ^ 2 * ‖P.gradient‖ := by rw [pow_succ]
    have hquartic :=
      P.gradientNormFourth_le_gradientCurvature_mul_inverseQuadratic h_hessianApprox_posDef
    have h_invQuad_pos : 0 < invQuad := by
      have hprod : 0 < P.gradientCurvature * invQuad :=
        (pow_pos hnorm_pos 4).trans_le hquartic
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hcurv_pos.le h)) hprod
    have hgamma_invQuad :
        P.doubleDoglegGamma h_hessianApprox_posDef.isUnit * invQuad =
          gDot ^ 2 / P.gradientCurvature := by
      unfold doubleDoglegGamma
      dsimp only
      rw [P.ofLp_newtonStep_eq_neg_mulVec_inv h_hessianApprox_posDef.isUnit,
        dotProduct_neg, neg_neg, hgDot_eq]
      change ‖P.gradient‖ ^ 4 / (P.gradientCurvature * invQuad) * invQuad =
        (‖P.gradient‖ ^ 2) ^ 2 / P.gradientCurvature
      field_simp [hcurv_pos.ne', h_invQuad_pos.ne']
    have hα_self_le_eta_inv : α * gDot ≤ η * invQuad := by
      calc
        α * gDot ≤ (gDot / P.gradientCurvature) * gDot :=
          mul_le_mul_of_nonneg_right hα_le hgDot_nonneg
        _ = gDot ^ 2 / P.gradientCurvature := by rw [div_mul_eq_mul_div, ← sq]
        _ = P.doubleDoglegGamma h_hessianApprox_posDef.isUnit * invQuad := hgamma_invQuad.symm
        _ ≤ η * invQuad := mul_le_mul_of_nonneg_right h_gamma_le_eta h_invQuad_pos.le
    rw [doubleDoglegIntermediateNewtonStep, WithLp.ofLp_sub, WithLp.ofLp_smul,
      P.ofLp_newtonStep_eq_neg_mulVec_inv, hcauchy, WithLp.ofLp_smul,
      dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_neg]
    change 0 ≤ -α • (η • (-invQuad)) - -α • (-α • gDot)
    simp only [smul_eq_mul]
    calc
      0 ≤ α * (η * invQuad - α * gDot) :=
        mul_nonneg hα_nonneg (sub_nonneg.mpr hα_self_le_eta_inv)
      _ = _ := by ring

/-- For a positive-definite Hessian and scaling `γ ≤ η ≤ 1`, the norm of the
double-dogleg step is nondecreasing on `[0, 2]`. -/
theorem norm_doubleDoglegPath_monotoneOn
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1) :
    MonotoneOn (fun τ : ℝ ↦ ‖P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ‖)
      (Set.Icc (0 : ℝ) 2) := by
  have _ := h_eta_le_one
  intro a ha b hb hab
  change ‖P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a‖ ≤
    ‖P.doubleDoglegPath h_hessianApprox_posDef.isUnit η b‖
  by_cases hb_one : b ≤ 1
  · have ha_one : a ≤ 1 := le_trans hab hb_one
    -- The first leg is the same ray through the Cauchy point as in the standard dogleg path.
    have hray : ‖a • P.cauchyPoint‖ ≤ ‖b • P.cauchyPoint‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1]
      exact mul_le_mul_of_nonneg_right hab (norm_nonneg P.cauchyPoint)
    rwa [P.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_posDef.isUnit η a
      ha_one,
      P.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_posDef.isUnit η b hb_one]
  · have hb_one_lt : 1 < b := lt_of_not_ge hb_one
    by_cases ha_one : a ≤ 1
    · have ha_to_cauchy :
          ‖P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a‖ ≤ ‖P.cauchyPoint‖ := by
        -- The first leg reaches the Cauchy point monotonically at `τ = 1`.
        have hray : ‖a • P.cauchyPoint‖ ≤ ‖P.cauchyPoint‖ := by
          rw [norm_smul, Real.norm_of_nonneg ha.1]
          simpa using mul_le_mul_of_nonneg_right ha_one (norm_nonneg P.cauchyPoint)
        rwa [P.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one
          h_hessianApprox_posDef.isUnit η a ha_one]
      have hsecond :
          ‖P.cauchyPoint‖ ≤ ‖P.doubleDoglegPath h_hessianApprox_posDef.isUnit η b‖ := by
        have hmono :
            MonotoneOn
              (fun t : ℝ ↦
                ‖P.cauchyPoint + t •
                  (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
                    P.cauchyPoint)‖)
              (Set.Ici (0 : ℝ)) :=
          norm_add_smul_sub_monotoneOn_of_inner_nonneg
            (P.inner_cauchyPoint_intermediateNewtonStep_sub_nonneg
              h_hessianApprox_posDef η h_gamma_le_eta)
        have hzero : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by
          simp
        have hb_shift : b - 1 ∈ Set.Ici (0 : ℝ) := by
          simpa [Set.mem_Ici] using sub_nonneg.mpr hb_one_lt.le
        have hb_shift_nonneg : (0 : ℝ) ≤ b - 1 := by
          linarith
        have hseg := hmono hzero hb_shift hb_shift_nonneg
        rw [P.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two
          h_hessianApprox_posDef.isUnit η b hb_one_lt hb.2]
        simpa using hseg
      exact le_trans ha_to_cauchy hsecond
    · have ha_one_lt : 1 < a := lt_of_not_ge ha_one
      have hmono :
          MonotoneOn
            (fun t : ℝ ↦
              ‖P.cauchyPoint + t •
                (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
                  P.cauchyPoint)‖)
            (Set.Ici (0 : ℝ)) :=
        norm_add_smul_sub_monotoneOn_of_inner_nonneg
          (P.inner_cauchyPoint_intermediateNewtonStep_sub_nonneg
            h_hessianApprox_posDef η h_gamma_le_eta)
      have ha_shift : a - 1 ∈ Set.Ici (0 : ℝ) := by
        simpa [Set.mem_Ici] using sub_nonneg.mpr ha_one_lt.le
      have hb_shift : b - 1 ∈ Set.Ici (0 : ℝ) := by
        simpa [Set.mem_Ici] using sub_nonneg.mpr hb_one_lt.le
      have hab_shift : a - 1 ≤ b - 1 := by
        linarith
      have hseg := hmono ha_shift hb_shift hab_shift
      -- The second leg reuses monotonicity of the norm along an outward segment.
      rw [P.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two
        h_hessianApprox_posDef.isUnit η a ha_one_lt ha.2,
        P.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two
          h_hessianApprox_posDef.isUnit η b hb_one_lt hb.2]
      exact hseg

/-- Applying the positive-definite Hessian approximation to the coordinates of the
Newton step returns the negative gradient coordinates. -/
theorem hessianApprox_mulVec_newtonStep_eq_neg_gradient
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) :
    P.hessianApprox.mulVec (P.newtonStep h_hessianApprox_posDef.isUnit).ofLp = -P.gradient.ofLp := by
  have hdet := (P.hessianApprox.isUnit_iff_isUnit_det).mp h_hessianApprox_posDef.isUnit
  rw [P.ofLp_newtonStep_eq_neg_mulVec_inv h_hessianApprox_posDef.isUnit,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- At any real scaling `t` of the Newton step `sᴺ` for a positive-definite Hessian,
the model value is `q(0) - (t - t² / 2) (-gᵀ sᴺ)`. -/
theorem quadraticModel_scaled_newtonStep_eq
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef)
    (t : ℝ) :
    P.quadraticModel (t • P.newtonStep h_hessianApprox_posDef.isUnit) =
      P.quadraticModel 0 -
        (t - t ^ (2 : ℕ) / 2) *
          (-dotProduct P.gradient.ofLp (P.newtonStep h_hessianApprox_posDef.isUnit).ofLp) := by
  let sN := P.newtonStep h_hessianApprox_posDef.isUnit
  have hsN : P.hessianApprox.mulVec sN.ofLp = -P.gradient.ofLp :=
    P.hessianApprox_mulVec_newtonStep_eq_neg_gradient h_hessianApprox_posDef
  have hinc := P.quadraticModel_increment_eq 0 sN t
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero,
    zero_add, hsN, dotProduct_neg] at hinc
  rw [dotProduct_comm sN.ofLp P.gradient.ofLp] at hinc
  linarith only [hinc]

/-- For a positive-definite Hessian, the quadratic model at a scaled Newton step
is nonincreasing as the scaling ranges over `[η, 1]`. -/
theorem quadraticModel_antitoneOn_scaled_newtonStep
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ) :
    AntitoneOn (fun t : ℝ ↦ P.quadraticModel (t • P.newtonStep h_hessianApprox_posDef.isUnit))
      (Set.Icc η 1) := by
  intro a ha b hb hab
  let sN := P.newtonStep h_hessianApprox_posDef.isUnit
  have hcoeff_nonneg : 0 ≤ -dotProduct P.gradient.ofLp sN.ofLp := by
    have hquad_nonneg := h_hessianApprox_posDef.posSemidef.dotProduct_mulVec_nonneg sN.ofLp
    rw [show P.hessianApprox.mulVec sN.ofLp = -P.gradient.ofLp from
      P.hessianApprox_mulVec_newtonStep_eq_neg_gradient h_hessianApprox_posDef,
      dotProduct_neg] at hquad_nonneg
    simpa only [star_trivial, dotProduct_comm sN.ofLp P.gradient.ofLp] using hquad_nonneg
  have hdiff : 0 ≤ (b - a) * (1 - (a + b) / 2) :=
    mul_nonneg (sub_nonneg.mpr hab) (by linarith [hb.2])
  have hscalar : a - a ^ 2 / 2 ≤ b - b ^ 2 / 2 := by nlinarith only [hdiff]
  change P.quadraticModel (b • sN) ≤ P.quadraticModel (a • sN)
  rw [P.quadraticModel_scaled_newtonStep_eq h_hessianApprox_posDef b,
    P.quadraticModel_scaled_newtonStep_eq h_hessianApprox_posDef a]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hscalar hcoeff_nonneg) _

/-- For a positive-definite Hessian and `γ ≤ η ≤ 1`, the model is nonincreasing
along the segment from the Cauchy point to the scaled Newton step. -/
theorem quadraticModel_antitoneOn_cauchy_to_intermediate
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1) :
    AntitoneOn
      (fun t : ℝ ↦
        P.quadraticModel
          (P.cauchyPoint + t •
            (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
              P.cauchyPoint)))
      (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  by_cases h_grad : P.gradient = 0
  · have hcauchy : P.cauchyPoint = 0 := by
      -- The zero-gradient branch collapses both breakpoints to the origin.
      rw [P.cauchyPoint_eq, P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad, smul_zero]
    have hnewton : P.newtonStep h_hessianApprox_posDef.isUnit = 0 := by
      rw [newtonStep, h_grad]
      simp
    simp [doubleDoglegIntermediateNewtonStep, hcauchy, hnewton]
  · let d : EuclideanSpace ℝ (Fin n) :=
      P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η - P.cauchyPoint
    let m : ℝ :=
      dotProduct P.gradient.ofLp d.ofLp + dotProduct d.ofLp (P.hessianApprox.mulVec P.cauchyPoint.ofLp)
    let q : ℝ := dotProduct d.ofLp (P.hessianApprox.mulVec d.ofLp)
    have hq_nonneg : 0 ≤ q := by
      -- Positive semidefiniteness controls the quadratic coefficient on the segment.
      unfold q
      exact h_hessianApprox_posDef.posSemidef.dotProduct_mulVec_nonneg d.ofLp
    have hone_sub_eta_nonneg : 0 ≤ 1 - η := by
      nlinarith
    have hgrad_d_nonpos : dotProduct P.gradient.ofLp d.ofLp ≤ 0 := by
      let α : ℝ := P.cauchyPointScale * P.radius / ‖P.gradient‖
      have hcauchy : P.cauchyPoint = -(α : ℝ) • P.gradient := by
        simpa [α] using P.cauchyPoint_eq_of_ne_zero h_grad
      have hscale_pos : 0 < P.cauchyPointScale := by
        by_cases h_curv : P.gradientCurvature ≤ 0
        · rw [P.cauchyPointScale_eq_one_of_nonpos_curvature h_curv]
          norm_num
        · have h_curv_pos : 0 < P.gradientCurvature := lt_of_not_ge h_curv
          rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos]
          have hratio_pos :
              0 < (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature) := by
            exact div_pos (pow_pos (norm_pos_iff.mpr h_grad) _) (mul_pos P.radius_pos h_curv_pos)
          exact lt_min hratio_pos zero_lt_one
      have hα_pos : 0 < α := by
        exact div_pos (mul_pos hscale_pos P.radius_pos) (norm_pos_iff.mpr h_grad)
      have hcpd_nonneg : 0 ≤ dotProduct P.cauchyPoint.ofLp d.ofLp := by
        simpa [d] using
          P.inner_cauchyPoint_intermediateNewtonStep_sub_nonneg
            h_hessianApprox_posDef η h_gamma_le_eta
      have hcoords :
          dotProduct P.cauchyPoint.ofLp d.ofLp =
            -α * dotProduct P.gradient.ofLp d.ofLp := by
        have hcauchy_ofLp : P.cauchyPoint.ofLp = -(α : ℝ) • P.gradient.ofLp := by
          rw [hcauchy, WithLp.ofLp_smul]
        rw [hcauchy_ofLp, smul_dotProduct, smul_eq_mul]
      rw [hcoords] at hcpd_nonneg
      by_contra! h
      exact (not_lt_of_ge hcpd_nonneg) (mul_neg_of_neg_of_pos (neg_neg_of_pos hα_pos) h)
    have hBsη :
        P.hessianApprox.mulVec
            (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η).ofLp =
          -η • P.gradient.ofLp := by
      rw [doubleDoglegIntermediateNewtonStep, WithLp.ofLp_smul, Matrix.mulVec_smul,
        P.hessianApprox_mulVec_newtonStep_eq_neg_gradient h_hessianApprox_posDef, smul_neg,
        neg_smul]
    have hmq_nonpos : m + q ≤ 0 := by
      have hd_sum :
          P.cauchyPoint + d =
            P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η := by
        simp [d]
      have hmq_eq : m + q = (1 - η) * dotProduct P.gradient.ofLp d.ofLp := by
        unfold m q
        calc
          _ = dotProduct P.gradient.ofLp d.ofLp +
                dotProduct d.ofLp (P.hessianApprox.mulVec (P.cauchyPoint + d).ofLp) := by
                  rw [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add]
                  ring
          _ = dotProduct P.gradient.ofLp d.ofLp + dotProduct d.ofLp (-η • P.gradient.ofLp) := by
                rw [hd_sum, hBsη]
          _ = _ := by
                rw [dotProduct_smul, smul_eq_mul, dotProduct_comm d.ofLp P.gradient.ofLp]
                ring
      rw [hmq_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hone_sub_eta_nonneg hgrad_d_nonpos
    have hslope_nonpos : m + ((a + b) / 2) * q ≤ 0 := by
      have hmid : (a + b) / 2 ≤ 1 := by linarith [hb.2]
      have hbound := mul_le_mul_of_nonneg_right hmid hq_nonneg
      linarith only [hbound, hmq_nonpos]
    have hdiff_nonpos :
        b * m + (1 / 2 : ℝ) * b ^ (2 : ℕ) * q ≤
          a * m + (1 / 2 : ℝ) * a ^ (2 : ℕ) * q := by
      have hfac :
          b * m + (1 / 2 : ℝ) * b ^ (2 : ℕ) * q -
              (a * m + (1 / 2 : ℝ) * a ^ (2 : ℕ) * q) =
            (b - a) * (m + ((a + b) / 2) * q) := by
        ring
      have hmul_nonpos :
          (b - a) * (m + ((a + b) / 2) * q) ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hslope_nonpos
      nlinarith [hfac, hmul_nonpos]
    have ha_model :
        P.quadraticModel (P.cauchyPoint + a • d) =
          P.quadraticModel P.cauchyPoint + (a * m + (1 / 2 : ℝ) * a ^ (2 : ℕ) * q) := by
      have hinc :
          P.quadraticModel (P.cauchyPoint + a • d) - P.quadraticModel P.cauchyPoint =
            a * m + (1 / 2 : ℝ) * a ^ (2 : ℕ) * q := by
        have hraw := P.quadraticModel_increment_eq P.cauchyPoint d a
        unfold m q
        ring_nf at hraw ⊢
        exact hraw
      linarith
    have hb_model :
        P.quadraticModel (P.cauchyPoint + b • d) =
          P.quadraticModel P.cauchyPoint + (b * m + (1 / 2 : ℝ) * b ^ (2 : ℕ) * q) := by
      have hinc :
          P.quadraticModel (P.cauchyPoint + b • d) - P.quadraticModel P.cauchyPoint =
            b * m + (1 / 2 : ℝ) * b ^ (2 : ℕ) * q := by
        have hraw := P.quadraticModel_increment_eq P.cauchyPoint d b
        unfold m q
        ring_nf at hraw ⊢
        exact hraw
      linarith
    have hsegment :
        P.quadraticModel (P.cauchyPoint + b • d) ≤ P.quadraticModel (P.cauchyPoint + a • d) := by
      rw [hb_model, ha_model]
      nlinarith
    simpa [d] using hsegment

/-- On `[1, 2]`, the double-dogleg path interpolates from the Cauchy point to the
scaled Newton step with affine parameter `τ - 1`. -/
theorem doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_le_of_le_two
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (τ : ℝ) (hτ₁ : 1 ≤ τ) (hτ₂ : τ ≤ 2) :
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      P.cauchyPoint + (τ - 1) •
        (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η - P.cauchyPoint) := by
  by_cases hτ : τ = 1
  · subst hτ
    -- At the breakpoint `τ = 1`, the shifted segment formula reduces to the Cauchy point.
    simp [P.doubleDoglegPath_one]
  · have hτ_lt : 1 < τ := lt_of_le_of_ne hτ₁ (Ne.symm hτ)
    -- Away from the breakpoint, reuse the existing open-interval segment formula.
    simpa using
      P.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two
        h_hessianApprox_posDef.isUnit η τ hτ_lt hτ₂

/-- For a positive-definite Hessian and any scaling, the quadratic model is
nonincreasing along the first double-dogleg leg on `[0, 1]`. -/
theorem quadraticModel_antitoneOn_doubleDoglegPath_firstLeg
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ) :
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hmono := P.quadraticModel_antitoneOn_cauchy_ray
  have hseg := hmono ha hb hab
  -- Rewrite the first leg into the canonical Cauchy ray already handled above.
  change P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η b) ≤
    P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a)
  rwa [P.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_posDef.isUnit η a ha.2,
    P.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one h_hessianApprox_posDef.isUnit η b hb.2]

/-- For a positive-definite Hessian and `γ ≤ η ≤ 1`, the quadratic model is
nonincreasing along the second double-dogleg leg on `[1, 2]`. -/
theorem quadraticModel_antitoneOn_doubleDoglegPath_secondLeg
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1) :
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (1 : ℝ) 2) := by
  intro a ha b hb hab
  have ha_shift : a - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [ha.1]
    · nlinarith [ha.2]
  have hb_shift : b - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [hb.1]
    · nlinarith [hb.2]
  have hab_shift : a - 1 ≤ b - 1 := by
    linarith
  have hmono :=
    P.quadraticModel_antitoneOn_cauchy_to_intermediate
      h_hessianApprox_posDef η h_gamma_le_eta h_eta_le_one
  have hseg := hmono ha_shift hb_shift hab_shift
  -- Rewrite the second leg into the canonical shifted segment controlled above.
  change P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η b) ≤
    P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a)
  rwa [P.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_le_of_le_two
      h_hessianApprox_posDef η a ha.1 ha.2,
    P.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_le_of_le_two
      h_hessianApprox_posDef η b hb.1 hb.2]

/-- For `2 < τ`, the last double-dogleg leg is the Newton ray at the affine
parameter `η + (τ - 2) (1 - η)`. -/
private theorem doubleDoglegPath_eq_smul_newtonStep_of_two_lt
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (τ : ℝ) (hτ : 2 < τ) :
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      (η + (τ - 2) * (1 - η)) • P.newtonStep h_hessianApprox_posDef.isUnit := by
  let sN : EuclideanSpace ℝ (Fin n) := P.newtonStep h_hessianApprox_posDef.isUnit
  rw [P.doubleDoglegPath_eq_intermediateNewtonStep_add_smul_of_two_lt
    h_hessianApprox_posDef.isUnit η τ hτ]
  change η • sN + (τ - 2) • (sN - η • sN) =
    (η + (τ - 2) * (1 - η)) • sN
  calc
    η • sN + (τ - 2) • (sN - η • sN)
        = η • sN + ((τ - 2) • sN - (τ - 2) • (η • sN)) := by
            rw [smul_sub]
    _ = η • sN + ((τ - 2) • sN + (τ - 2) • (-η • sN)) := by
          simp [sub_eq_add_neg]
    _ = η • sN + ((τ - 2) • sN + (-((τ - 2) * η)) • sN) := by
          simp [smul_smul]
    _ = (η + ((τ - 2) + -((τ - 2) * η))) • sN := by
          rw [← add_smul, ← add_smul]
    _ = (η + (τ - 2) * (1 - η)) • sN := by
          congr 1
          ring

/-- For `2 ≤ τ`, including the intermediate breakpoint, the last double-dogleg
leg is the Newton ray at the affine parameter `η + (τ - 2) (1 - η)`. -/
theorem doubleDoglegPath_eq_smul_newtonStep_of_two_le
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (τ : ℝ) (hτ : 2 ≤ τ) :
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      (η + (τ - 2) * (1 - η)) • P.newtonStep h_hessianApprox_posDef.isUnit := by
  by_cases hτ_eq : τ = 2
  · subst hτ_eq
    -- At the breakpoint `τ = 2`, the affine Newton parameter is exactly `η`.
    simp [P.doubleDoglegPath_two, doubleDoglegIntermediateNewtonStep]
  · have hτ_lt : 2 < τ := lt_of_le_of_ne hτ (Ne.symm hτ_eq)
    -- Away from the breakpoint, reuse the open third-leg parameterization.
    simpa using
      P.doubleDoglegPath_eq_smul_newtonStep_of_two_lt
        h_hessianApprox_posDef η τ hτ_lt

/-- For a positive-definite Hessian and `η ≤ 1`, the quadratic model is
nonincreasing along the third double-dogleg leg on `[2, 3]`. -/
theorem quadraticModel_antitoneOn_doubleDoglegPath_thirdLeg
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_eta_le_one : η ≤ 1) :
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (2 : ℝ) 3) := by
  let u : ℝ → ℝ := fun τ ↦ η + (τ - 2) * (1 - η)
  have hscale : 0 ≤ 1 - η := sub_nonneg.mpr h_eta_le_one
  have hu_mem {τ : ℝ} (hτ : τ ∈ Set.Icc (2 : ℝ) 3) : u τ ∈ Set.Icc η 1 := by
    have hlower := mul_nonneg (sub_nonneg.mpr hτ.1) hscale
    have hupper := mul_le_mul_of_nonneg_right (show τ - 2 ≤ 1 by linarith [hτ.2]) hscale
    constructor
    · dsimp [u]
      linarith
    · dsimp [u]
      linarith
  intro a ha b hb hab
  have huab : u a ≤ u b :=
    add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hab 2) hscale) η
  have hseg := P.quadraticModel_antitoneOn_scaled_newtonStep h_hessianApprox_posDef η
    (hu_mem ha) (hu_mem hb) huab
  change P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η b) ≤
    P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a)
  rw [P.doubleDoglegPath_eq_smul_newtonStep_of_two_le h_hessianApprox_posDef η a ha.1,
    P.doubleDoglegPath_eq_smul_newtonStep_of_two_le h_hessianApprox_posDef η b hb.1]
  exact hseg

/-- For a positive-definite Hessian and `γ ≤ η ≤ 1`, the intermediate scaled
Newton step has model value at most that of the Cauchy point. -/
theorem quadraticModel_intermediate_le_cauchy
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1) :
    P.quadraticModel (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η) ≤
      P.quadraticModel P.cauchyPoint := by
  have hmono :=
    P.quadraticModel_antitoneOn_cauchy_to_intermediate h_hessianApprox_posDef η
      h_gamma_le_eta h_eta_le_one
  have hseg := hmono (a := 0) (b := 1) (by simp) (by simp) zero_le_one
  -- Specialize the middle-segment antitonicity at the two breakpoints.
  simpa [doubleDoglegIntermediateNewtonStep] using hseg

/-- For a positive-definite Hessian and `η ≤ 1`, the Newton step has model
value at most that of the intermediate scaled Newton step. -/
theorem quadraticModel_newtonStep_le_intermediate
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_eta_le_one : η ≤ 1) :
    P.quadraticModel (P.newtonStep h_hessianApprox_posDef.isUnit) ≤
      P.quadraticModel (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η) := by
  have hmono := P.quadraticModel_antitoneOn_scaled_newtonStep h_hessianApprox_posDef η
  have hseg := hmono ⟨le_rfl, h_eta_le_one⟩ ⟨h_eta_le_one, le_rfl⟩ h_eta_le_one
  -- Specialize the Newton-ray antitonicity at `t = η` and `t = 1`.
  simpa [doubleDoglegIntermediateNewtonStep] using hseg

/-- For a positive-definite Hessian and `γ ≤ η ≤ 1`, the quadratic model is
nonincreasing along the full double-dogleg path on `[0, 3]`. -/
theorem quadraticModel_antitoneOn_doubleDoglegPath
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1) :
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (0 : ℝ) 3) := by
  have hfirst := P.quadraticModel_antitoneOn_doubleDoglegPath_firstLeg h_hessianApprox_posDef η
  have hsecond :=
    P.quadraticModel_antitoneOn_doubleDoglegPath_secondLeg
      h_hessianApprox_posDef η h_gamma_le_eta h_eta_le_one
  have hthird :=
    P.quadraticModel_antitoneOn_doubleDoglegPath_thirdLeg
      h_hessianApprox_posDef η h_eta_le_one
  intro a ha b hb hab
  by_cases hb_one : b ≤ 1
  · have ha_one : a ≤ 1 := le_trans hab hb_one
    -- Both parameters lie on the first leg, so the first-leg antitonicity closes the goal.
    exact hfirst ⟨ha.1, ha_one⟩ ⟨hb.1, hb_one⟩ hab
  · have hb_one_lt : 1 < b := lt_of_not_ge hb_one
    by_cases hb_two : b ≤ 2
    · by_cases ha_one : a ≤ 1
      · have hb_to_one :
            P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η b) ≤
              P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η 1) := by
          -- Crossing from the second leg back to the first leg goes through `τ = 1`.
          exact hsecond (by simp) ⟨hb_one_lt.le, hb_two⟩ hb_one_lt.le
        have hone_to_ha :
            P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η 1) ≤
              P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a) := by
          exact hfirst ⟨ha.1, ha_one⟩ (by simp) ha_one
        exact le_trans hb_to_one hone_to_ha
      · have ha_one_lt : 1 < a := lt_of_not_ge ha_one
        have ha_two : a ≤ 2 := le_trans hab hb_two
        -- Both parameters lie on the second leg.
        exact hsecond ⟨ha_one_lt.le, ha_two⟩ ⟨hb_one_lt.le, hb_two⟩ hab
    · have hb_two_lt : 2 < b := lt_of_not_ge hb_two
      by_cases ha_two : a ≤ 2
      · have hb_to_two :
            P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η b) ≤
              P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η 2) := by
          -- Crossing from the third leg goes first through the breakpoint `τ = 2`.
          exact hthird ⟨le_rfl, by norm_num⟩ ⟨hb_two_lt.le, hb.2⟩ hb_two_lt.le
        by_cases ha_one : a ≤ 1
        · have htwo_to_one :
              P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η 2) ≤
                P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η 1) := by
            exact hsecond (by simp) (by simp) one_le_two
          have hone_to_ha :
              P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η 1) ≤
                P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a) := by
            exact hfirst ⟨ha.1, ha_one⟩ (by simp) ha_one
          exact le_trans hb_to_two (le_trans htwo_to_one hone_to_ha)
        · have ha_one_lt : 1 < a := lt_of_not_ge ha_one
          have htwo_to_ha :
              P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η 2) ≤
                P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η a) := by
            exact hsecond ⟨ha_one_lt.le, ha_two⟩ (by simp) ha_two
          exact le_trans hb_to_two htwo_to_ha
      · have ha_two_lt : 2 < a := lt_of_not_ge ha_two
        -- Both parameters lie on the third leg.
        exact hthird ⟨ha_two_lt.le, ha.2⟩ ⟨hb_two_lt.le, hb.2⟩ hab

end TrustRegionSubproblem
