/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.Subproblem
import ReasLib.Optimization.Algorithms.TrustRegion.Optimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cauchy point of a trust-region model

The negative-gradient boundary step minimizes the linear model on the
Euclidean trust region. The Cauchy point minimizes the quadratic model along
the feasible part of the same ray. It reaches the boundary for nonpositive
curvature and clips the unconstrained ray minimizer to the radius for
positive curvature. The predicted reduction has an explicit lower bound
in terms of the radius, gradient norm, and Hessian operator norm, which
also applies to an exact subproblem solution.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

variable {n : ℕ}

/-- The curvature term `g_kᵀ B_k g_k` along the steepest-descent ray. -/
def TrustRegionSubproblem.gradientCurvature (P : TrustRegionSubproblem n) : ℝ :=
  dotProduct P.gradient.ofLp (P.hessianApprox.mulVec P.gradient.ofLp)

/-- A step solves the linearized trust-region subproblem when it is feasible and minimizes the
linear model `f(x_k) + g_kᵀ s`, equivalently `s ↦ g_kᵀ s`, on the trust region. -/
def TrustRegionSubproblem.IsLinearizedSolution
    (P : TrustRegionSubproblem n) (sG : EuclideanSpace ℝ (Fin n)) : Prop :=
  sG ∈ P.feasibleSet ∧
    IsMinOn (fun s : EuclideanSpace ℝ (Fin n) ↦ dotProduct P.gradient.ofLp s.ofLp) P.feasibleSet sG

/-- A linearized trust-region solution is a feasible minimizer of the linear term `g_kᵀ s`. -/
theorem TrustRegionSubproblem.isLinearizedSolution_iff_mem_feasibleSet_and_isMinOn
    (P : TrustRegionSubproblem n) (sG : EuclideanSpace ℝ (Fin n)) :
    P.IsLinearizedSolution sG ↔
      sG ∈ P.feasibleSet ∧
        IsMinOn (fun s : EuclideanSpace ℝ (Fin n) ↦ dotProduct P.gradient.ofLp s.ofLp) P.feasibleSet sG :=
  Iff.rfl

/-- Expanding `IsLinearizedSolution` gives feasibility together with
minimality of the linearized model on the trust region. -/
theorem TrustRegionSubproblem.isLinearizedSolution_iff
    (P : TrustRegionSubproblem n) (sG : EuclideanSpace ℝ (Fin n)) :
    P.IsLinearizedSolution sG ↔
      sG ∈ P.feasibleSet ∧
        ∀ s : EuclideanSpace ℝ (Fin n), s ∈ P.feasibleSet →
          dotProduct P.gradient.ofLp sG.ofLp ≤ dotProduct P.gradient.ofLp s.ofLp := by
  rw [TrustRegionSubproblem.isLinearizedSolution_iff_mem_feasibleSet_and_isMinOn, isMinOn_iff]

/-- The boundary steepest-descent step `s_k^G` used in the Cauchy-point construction. When
`g_k = 0`, this declaration uses the canonical feasible minimizer `0`. -/
def TrustRegionSubproblem.gradientBoundaryStep (P : TrustRegionSubproblem n) : EuclideanSpace ℝ (Fin n) :=
  if P.gradient = 0 then 0 else -((P.radius / ‖P.gradient‖) : ℝ) • P.gradient

/-- If `g_k ≠ 0`, the boundary steepest-descent step is `-(Δ_k / ‖g_k‖) • g_k`. -/
theorem TrustRegionSubproblem.gradientBoundaryStep_eq_of_ne_zero
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) :
    P.gradientBoundaryStep = -((P.radius / ‖P.gradient‖) : ℝ) • P.gradient := by
  -- In the nondegenerate branch, `gradientBoundaryStep` unfolds to the explicit normalized
  -- negative-gradient step.
  simp [TrustRegionSubproblem.gradientBoundaryStep, h_grad]

/-- If `g_k = 0`, the boundary steepest-descent step is the zero step. -/
theorem TrustRegionSubproblem.gradientBoundaryStep_eq_zero_of_eq_zero
    (P : TrustRegionSubproblem n) (h_grad : P.gradient = 0) :
    P.gradientBoundaryStep = 0 := by
  -- In the degenerate branch, the owner definition already chooses the zero feasible step.
  simp [TrustRegionSubproblem.gradientBoundaryStep, h_grad]

/-- For a nonzero gradient, the steepest-descent step lies on the trust-region boundary
`‖s_k^G‖ = Δ_k`. -/
lemma TrustRegionSubproblem.gradientBoundaryStep_norm_eq_radius_of_ne_zero
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) :
    ‖P.gradientBoundaryStep‖ = P.radius := by
  -- Rewrite to the explicit normalized negative-gradient step and evaluate its norm.
  rw [P.gradientBoundaryStep_eq_of_ne_zero h_grad]
  have h_gradient_norm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
  calc
    ‖-((P.radius / ‖P.gradient‖) : ℝ) • P.gradient‖
        = ‖-((P.radius / ‖P.gradient‖) : ℝ)‖ * ‖P.gradient‖ := by
            simpa using (norm_smul (-((P.radius / ‖P.gradient‖) : ℝ)) P.gradient)
    _ = ‖(P.radius / ‖P.gradient‖ : ℝ)‖ * ‖P.gradient‖ := by
          simp
    _ = (P.radius / ‖P.gradient‖) * ‖P.gradient‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg P.radius_pos.le (norm_nonneg _))]
    _ = P.radius := by
          field_simp [h_gradient_norm_pos.ne']

/-- The boundary steepest-descent step solves the linearized trust-region subproblem. -/
theorem TrustRegionSubproblem.gradientBoundaryStep_isLinearizedSolution
    (P : TrustRegionSubproblem n) :
    P.IsLinearizedSolution P.gradientBoundaryStep := by
  rw [TrustRegionSubproblem.isLinearizedSolution_iff]
  constructor
  · -- First verify that the explicit steepest-descent step is feasible.
    by_cases h_grad : P.gradient = 0
    · rw [P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad,
        TrustRegionSubproblem.mem_feasibleSet_iff]
      simpa using P.radius_pos.le
    · rw [TrustRegionSubproblem.mem_feasibleSet_iff,
        P.gradientBoundaryStep_norm_eq_radius_of_ne_zero h_grad]
  · intro s hs
    by_cases h_grad : P.gradient = 0
    · -- If the gradient vanishes, the linearized objective is constant on the feasible set.
      simp [P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad, h_grad]
    · have hnorm_sq : dotProduct P.gradient.ofLp P.gradient.ofLp = ‖P.gradient‖ ^ (2 : ℕ) := by
        calc
          dotProduct P.gradient.ofLp P.gradient.ofLp = ∑ i, P.gradient i * P.gradient i := by
            simp [dotProduct]
          _ = ∑ i, P.gradient i ^ (2 : ℕ) := by
            simp [pow_two]
          _ = ‖P.gradient‖ ^ (2 : ℕ) := by
            exact (EuclideanSpace.real_norm_sq_eq P.gradient).symm
      have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
      have hstep :
          dotProduct P.gradient.ofLp P.gradientBoundaryStep.ofLp = -P.radius * ‖P.gradient‖ := by
        -- Evaluate the linearized model at the explicit negative-gradient boundary step.
        have hinner_step :
            dotProduct P.gradient.ofLp P.gradientBoundaryStep.ofLp =
              inner ℝ P.gradient P.gradientBoundaryStep := by
          calc
            dotProduct P.gradient.ofLp P.gradientBoundaryStep.ofLp
                = dotProduct P.gradientBoundaryStep.ofLp P.gradient.ofLp := by
                    rw [dotProduct_comm]
            _ = inner ℝ P.gradient P.gradientBoundaryStep := by
                  simpa using
                    (EuclideanSpace.inner_eq_star_dotProduct P.gradient P.gradientBoundaryStep).symm
        rw [hinner_step, P.gradientBoundaryStep_eq_of_ne_zero h_grad, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [pow_two, hnorm_pos.ne']
      have habs : |dotProduct P.gradient.ofLp s.ofLp| ≤ ‖P.gradient‖ * ‖s‖ := by
        have hinner : dotProduct P.gradient.ofLp s.ofLp = inner ℝ P.gradient s := by
          calc
            dotProduct P.gradient.ofLp s.ofLp = dotProduct s.ofLp P.gradient.ofLp := by
              rw [dotProduct_comm]
            _ = inner ℝ P.gradient s := by
                  simpa using (EuclideanSpace.inner_eq_star_dotProduct P.gradient s).symm
        rw [hinner]
        simpa using abs_real_inner_le_norm P.gradient s
      have hs_norm : ‖s‖ ≤ P.radius := (TrustRegionSubproblem.mem_feasibleSet_iff P s).mp hs
      have hs_lower : -(‖P.gradient‖ * ‖s‖) ≤ dotProduct P.gradient.ofLp s.ofLp :=
        (abs_le.mp habs).1
      have hboundary_lower : -P.radius * ‖P.gradient‖ ≤ dotProduct P.gradient.ofLp s.ofLp := by
        nlinarith [hs_lower, hs_norm, norm_nonneg P.gradient]
      simpa [hstep] using hboundary_lower

/-- On the ordinary Euclidean ball, a nonzero-gradient
linearized minimizer is the boundary steepest-descent step. -/
theorem TrustRegionSubproblem.gradientBoundaryStep_eq_of_isLinearizedSolution
    (Q : TrustRegionSubproblem n) {y : EuclideanSpace ℝ (Fin n)} (h_gradient : Q.gradient ≠ 0)
    (h_y : Q.IsLinearizedSolution y) :
    y = Q.gradientBoundaryStep := by
  rw [Q.isLinearizedSolution_iff] at h_y
  rcases h_y with ⟨hy_feasible, hmin⟩
  have hy_norm_le : ‖y‖ ≤ Q.radius :=
    (Q.mem_feasibleSet_iff y).1 hy_feasible
  have hlin :
      ∀ s : EuclideanSpace ℝ (Fin n), s ∈ Q.feasibleSet → 0 ≤ dotProduct (s - y).ofLp Q.gradient.ofLp := by
    intro s hs
    have hcompare : dotProduct Q.gradient.ofLp y.ofLp ≤ dotProduct Q.gradient.ofLp s.ofLp :=
      hmin s hs
    have hsub : 0 ≤ dotProduct Q.gradient.ofLp s.ofLp - dotProduct Q.gradient.ofLp y.ofLp :=
      sub_nonneg.mpr hcompare
    rw [WithLp.ofLp_sub, dotProduct_comm _ Q.gradient.ofLp, dotProduct_sub]
    exact hsub
  -- The closed-ball normal-cone lemma packages the equality case of the linear minimization.
  rcases Q.exists_multiplier_of_ballLinearMin (r := Q.gradient) hy_norm_le hlin with
    ⟨lambdaStar, hlambda_nonneg, hresidual, hcomplementarity⟩
  have hlambda_ne : lambdaStar ≠ 0 := by
    intro hlambda_zero
    apply h_gradient
    simp [hresidual, hlambda_zero]
  have hy_boundary : ‖y‖ = Q.radius := by
    have hgap_zero : Q.radius - ‖y‖ = 0 := by
      exact (eq_zero_or_eq_zero_of_mul_eq_zero hcomplementarity).resolve_left hlambda_ne
    linarith
  have hgrad_norm :
      ‖Q.gradient‖ = lambdaStar * Q.radius := by
    calc
      ‖Q.gradient‖ = ‖-lambdaStar • y‖ := by rw [hresidual]
      _ = |(-lambdaStar : ℝ)| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = lambdaStar * Q.radius := by
            rw [abs_of_nonpos (neg_nonpos.mpr hlambda_nonneg), neg_neg, hy_boundary]
  have hscale :
      (Q.radius / ‖Q.gradient‖) * lambdaStar = 1 := by
    have hgrad_norm_ne : ‖Q.gradient‖ ≠ 0 :=
      norm_ne_zero_iff.mpr h_gradient
    calc
      (Q.radius / ‖Q.gradient‖) * lambdaStar = (Q.radius * lambdaStar) / ‖Q.gradient‖ := by ring
      _ = ‖Q.gradient‖ / ‖Q.gradient‖ := by rw [mul_comm Q.radius, ← hgrad_norm]
      _ = 1 := by exact div_self hgrad_norm_ne
  have hy_formula :
      y = -((Q.radius / ‖Q.gradient‖) : ℝ) • Q.gradient := by
    -- Rescale the normal-cone identity to recover the explicit boundary-step formula.
    calc
      y = ((Q.radius / ‖Q.gradient‖) * lambdaStar) • y := by rw [hscale, one_smul]
      _ = -((Q.radius / ‖Q.gradient‖) : ℝ) • Q.gradient := by
            calc
              ((Q.radius / ‖Q.gradient‖) * lambdaStar) • y =
                  -((Q.radius / ‖Q.gradient‖) : ℝ) • (-lambdaStar • y) := by
                rw [smul_smul, neg_mul_neg]
              _ = -((Q.radius / ‖Q.gradient‖) : ℝ) • Q.gradient := by
                rw [← hresidual]
  -- Rescale the normal-cone identity to recover the explicit boundary step formula.
  calc
    y = -((Q.radius / ‖Q.gradient‖) : ℝ) • Q.gradient := hy_formula
    _ = Q.gradientBoundaryStep := by
      symm
      exact Q.gradientBoundaryStep_eq_of_ne_zero h_gradient

/-- The nonnegative multiples of the boundary steepest-descent step `s_k^G`.
For a zero gradient this ray is the singleton containing the zero step. -/
def TrustRegionSubproblem.gradientRaySet (P : TrustRegionSubproblem n) : Set (EuclideanSpace ℝ (Fin n)) :=
  { s | ∃ τ : ℝ, 0 ≤ τ ∧ s = τ • P.gradientBoundaryStep }

/-- The intersection of the trust ball with the nonnegative ray through `s_k^G`. -/
def TrustRegionSubproblem.gradientRayFeasibleSet (P : TrustRegionSubproblem n) : Set (EuclideanSpace ℝ (Fin n)) :=
  P.feasibleSet ∩ P.gradientRaySet

/-- The scalar `τ_k` that rescales the boundary steepest-descent step to the Cauchy point.
It equals one for nonpositive curvature. For positive curvature it is the unconstrained
ray minimizer `‖g_k‖^3 / (Δ_k * g_kᵀ B_k g_k)` clipped above by one. -/
def TrustRegionSubproblem.cauchyPointScale (P : TrustRegionSubproblem n) : ℝ :=
  if P.gradientCurvature ≤ 0 then 1
  else
    min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1

/-- If `g_kᵀ B_k g_k ≤ 0`, then `τ_k = 1`. -/
theorem TrustRegionSubproblem.cauchyPointScale_eq_one_of_nonpos_curvature
    (P : TrustRegionSubproblem n)
    (h_curv : P.gradientCurvature ≤ 0) :
    P.cauchyPointScale = 1 := by
  -- The piecewise definition selects the boundary value in the nonpositive-curvature branch.
  simp [TrustRegionSubproblem.cauchyPointScale, h_curv]

/-- If `g_kᵀ B_k g_k > 0`, then
`τ_k = min (‖g_k‖^3 / (Δ_k * g_kᵀ B_k g_k)) 1`. -/
theorem TrustRegionSubproblem.cauchyPointScale_eq_min_of_pos_curvature
    (P : TrustRegionSubproblem n)
    (h_curv : 0 < P.gradientCurvature) :
    P.cauchyPointScale =
      min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 := by
  -- The positive-curvature branch keeps exactly the clipped minimizer formula.
  rw [TrustRegionSubproblem.cauchyPointScale, if_neg (not_le_of_gt h_curv)]

/-- The Cauchy scale is nonnegative. -/
lemma TrustRegionSubproblem.cauchyPointScale_nonneg
    (P : TrustRegionSubproblem n) :
    0 ≤ P.cauchyPointScale := by
  by_cases h_curv : P.gradientCurvature ≤ 0
  · -- The nonpositive-curvature branch fixes the scale at `1`.
    rw [P.cauchyPointScale_eq_one_of_nonpos_curvature h_curv]
    norm_num
  · have h_curv_pos : 0 < P.gradientCurvature := lt_of_not_ge h_curv
    have hratio_nonneg :
        0 ≤ (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature) := by
      exact div_nonneg (pow_nonneg (norm_nonneg _) _) (mul_nonneg P.radius_pos.le h_curv_pos.le)
    -- In the positive-curvature branch, both entries of the `min` are nonnegative.
    rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos]
    exact le_min hratio_nonneg zero_le_one

/-- The Cauchy scale is at most one. -/
lemma TrustRegionSubproblem.cauchyPointScale_le_one
    (P : TrustRegionSubproblem n) :
    P.cauchyPointScale ≤ 1 := by
  by_cases h_curv : P.gradientCurvature ≤ 0
  · -- The nonpositive-curvature branch gives equality with `1`.
    rw [P.cauchyPointScale_eq_one_of_nonpos_curvature h_curv]
  · have h_curv_pos : 0 < P.gradientCurvature := lt_of_not_ge h_curv
    -- The positive-curvature branch is the minimum of the curvature-dependent ratio and `1`.
    rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos]
    exact min_le_right _ _

/-- The Cauchy point is `τ_k • s_k^G`, where `s_k^G` is the boundary steepest-descent step
and `τ_k` is the scale determined by `g_kᵀ B_k g_k`. It is zero when the gradient vanishes. -/
def TrustRegionSubproblem.cauchyPoint (P : TrustRegionSubproblem n) : EuclideanSpace ℝ (Fin n) :=
  P.cauchyPointScale • P.gradientBoundaryStep

/-- A step is a Cauchy point on the gradient ray if it belongs to the feasible nonnegative
ray through `s_k^G` and minimizes the quadratic model there. -/
def TrustRegionSubproblem.IsCauchyPointOnGradientRay
    (P : TrustRegionSubproblem n) (sC : EuclideanSpace ℝ (Fin n)) : Prop :=
  sC ∈ P.gradientRayFeasibleSet ∧
    IsMinOn P.quadraticModel P.gradientRayFeasibleSet sC

/-- A Cauchy point on the gradient ray belongs to the feasible ray and minimizes the quadratic
model on that set. -/
theorem TrustRegionSubproblem.isCauchyPointOnGradientRay_iff_mem_gradientRayFeasibleSet_and_isMinOn
    (P : TrustRegionSubproblem n) (sC : EuclideanSpace ℝ (Fin n)) :
    P.IsCauchyPointOnGradientRay sC ↔
      sC ∈ P.gradientRayFeasibleSet ∧ IsMinOn P.quadraticModel P.gradientRayFeasibleSet sC :=
  Iff.rfl

/-- A Cauchy point on the gradient ray is feasible, is a nonnegative multiple of `s_k^G`,
and has model value at most that of every feasible nonnegative multiple of `s_k^G`. -/
theorem TrustRegionSubproblem.isCauchyPointOnGradientRay_iff
    (P : TrustRegionSubproblem n) (sC : EuclideanSpace ℝ (Fin n)) :
    P.IsCauchyPointOnGradientRay sC ↔
      sC ∈ P.feasibleSet ∧
        ∃ τC : ℝ, 0 ≤ τC ∧ sC = τC • P.gradientBoundaryStep ∧
          ∀ s : EuclideanSpace ℝ (Fin n), (∃ τ : ℝ, 0 ≤ τ ∧ s = τ • P.gradientBoundaryStep) →
              s ∈ P.feasibleSet →
            P.quadraticModel sC ≤ P.quadraticModel s := by
  rw [TrustRegionSubproblem.isCauchyPointOnGradientRay_iff_mem_gradientRayFeasibleSet_and_isMinOn,
    isMinOn_iff]
  constructor
  · rintro ⟨hsC, hmin⟩
    rcases hsC with ⟨hsC_feasible, τC, hτC, hsC_ray⟩
    refine ⟨hsC_feasible, τC, hτC, hsC_ray, ?_⟩
    intro s hs_ray hs_feasible
    exact hmin s ⟨hs_feasible, hs_ray⟩
  · rintro ⟨hsC_feasible, τC, hτC, hsC_ray, hmin⟩
    refine ⟨⟨hsC_feasible, ⟨τC, hτC, hsC_ray⟩⟩, ?_⟩
    intro s hs
    exact hmin s hs.2 hs.1

/-- For a nonzero gradient and a nonnegative ray parameter `τ`, the step `τ • s_k^G`
is feasible exactly when `τ ≤ 1`. -/
lemma TrustRegionSubproblem.nonneg_smul_gradientBoundaryStep_mem_feasibleSet_iff
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ • P.gradientBoundaryStep ∈ P.feasibleSet ↔ τ ≤ 1 := by
  -- Normalize the feasible-ray condition using the boundary norm of `gradientBoundaryStep`.
  rw [TrustRegionSubproblem.mem_feasibleSet_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ,
    P.gradientBoundaryStep_norm_eq_radius_of_ne_zero h_grad]
  constructor
  · intro h
    nlinarith [h, P.radius_pos]
  · intro h
    nlinarith [h, P.radius_pos]

/-- The predicted reduction along the steepest-descent ray at `-α • g` is the scalar
quadratic with linear coefficient `‖g‖²` and quadratic coefficient `-gᵀ B g / 2`,
for every real multiplier `α`. -/
lemma TrustRegionSubproblem.predictedReduction_eq_negGradientStep
    (P : TrustRegionSubproblem n) (α : ℝ) :
    P.predictedReduction (-(α : ℝ) • P.gradient) =
      α * ‖P.gradient‖ ^ (2 : ℕ) - (1 / 2 : ℝ) * α ^ (2 : ℕ) * P.gradientCurvature := by
  have hnorm_sq : dotProduct P.gradient.ofLp P.gradient.ofLp = ‖P.gradient‖ ^ (2 : ℕ) := by
    calc
      dotProduct P.gradient.ofLp P.gradient.ofLp = ∑ i, P.gradient i * P.gradient i := by
        simp [dotProduct]
      _ = ∑ i, P.gradient i ^ (2 : ℕ) := by
        simp [pow_two]
      _ = ‖P.gradient‖ ^ (2 : ℕ) := by
        exact (EuclideanSpace.real_norm_sq_eq P.gradient).symm
  -- Expand the quadratic model once along the negative-gradient ray and collect scalars.
  calc
    P.predictedReduction (-(α : ℝ) • P.gradient)
        =
          -(dotProduct P.gradient.ofLp ((-(α : ℝ) • P.gradient).ofLp)) -
            (1 / 2 : ℝ) *
              dotProduct ((-(α : ℝ) • P.gradient).ofLp)
                (P.hessianApprox.mulVec ((-(α : ℝ) • P.gradient).ofLp)) := by
          simp [TrustRegionSubproblem.predictedReduction_eq,
            TrustRegionSubproblem.quadraticModel_eq]
          ring
    _ =
        α * dotProduct P.gradient.ofLp P.gradient.ofLp -
          (1 / 2 : ℝ) * α ^ (2 : ℕ) * P.gradientCurvature := by
        rw [WithLp.ofLp_smul, dotProduct_smul, Matrix.mulVec_smul, dotProduct_smul]
        simp [TrustRegionSubproblem.gradientCurvature, pow_two, mul_assoc, mul_left_comm,
          mul_comm, smul_dotProduct]
    _ = α * ‖P.gradient‖ ^ (2 : ℕ) - (1 / 2 : ℝ) * α ^ (2 : ℕ) * P.gradientCurvature := by
        rw [hnorm_sq]

/-- For a nonzero gradient, the predicted reduction along the boundary steepest-descent
direction is a scalar quadratic in the step multiplier. -/
lemma TrustRegionSubproblem.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) (τ : ℝ) :
    P.predictedReduction (τ • P.gradientBoundaryStep) =
      τ * P.radius * ‖P.gradient‖ -
        (1 / 2 : ℝ) * τ ^ (2 : ℕ) * P.radius ^ (2 : ℕ) * P.gradientCurvature /
          (‖P.gradient‖ ^ (2 : ℕ)) := by
  have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
  -- Rewrite the boundary step to the explicit negative-gradient ray, then specialize the scalar
  -- predicted-reduction formula.
  rw [P.gradientBoundaryStep_eq_of_ne_zero h_grad]
  calc
    P.predictedReduction (τ • (-((P.radius / ‖P.gradient‖) : ℝ) • P.gradient))
      = P.predictedReduction (-((τ * (P.radius / ‖P.gradient‖)) : ℝ) • P.gradient) := by
          congr 1
          rw [smul_smul]
          congr 1
          ring
    _ =
        (τ * (P.radius / ‖P.gradient‖)) * ‖P.gradient‖ ^ (2 : ℕ) -
          (1 / 2 : ℝ) * (τ * (P.radius / ‖P.gradient‖)) ^ (2 : ℕ) * P.gradientCurvature :=
        P.predictedReduction_eq_negGradientStep (τ * (P.radius / ‖P.gradient‖))
    _ =
        τ * P.radius * ‖P.gradient‖ -
          (1 / 2 : ℝ) * τ ^ (2 : ℕ) * P.radius ^ (2 : ℕ) * P.gradientCurvature /
            (‖P.gradient‖ ^ (2 : ℕ)) := by
          field_simp [pow_two, hnorm_pos.ne']

/-- For a nonzero gradient, the Cauchy scale minimizes the quadratic model among feasible
nonnegative multiples of the boundary steepest-descent step. -/
private lemma TrustRegionSubproblem.cauchyPoint_onGradientRay_le_of_feasible
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hfeas : τ • P.gradientBoundaryStep ∈ P.feasibleSet) :
    P.quadraticModel (P.cauchyPointScale • P.gradientBoundaryStep) ≤
      P.quadraticModel (τ • P.gradientBoundaryStep) := by
  have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
  have hτ_le_one : τ ≤ 1 :=
    (P.nonneg_smul_gradientBoundaryStep_mem_feasibleSet_iff h_grad hτ).1 hfeas
  have hpred :
      P.predictedReduction (τ • P.gradientBoundaryStep) ≤
        P.predictedReduction (P.cauchyPointScale • P.gradientBoundaryStep) := by
    by_cases h_curv : P.gradientCurvature ≤ 0
    · have hτk_eq : P.cauchyPointScale = 1 :=
        P.cauchyPointScale_eq_one_of_nonpos_curvature h_curv
      have hboundary_formula (u : ℝ) :
          P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
              P.predictedReduction (u • P.gradientBoundaryStep) =
            P.radius * (1 - u) *
                (2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + u)) /
              (2 * ‖P.gradient‖ ^ (2 : ℕ)) := by
        rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad (1 : ℝ),
          P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
        field_simp [pow_two, hnorm_pos.ne']
        ring
      have hfactor_nonneg :
          0 ≤ 2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + τ) := by
        have hcurv_term_nonpos :
            P.radius * P.gradientCurvature * (1 + τ) ≤ 0 := by
          have hradius_curv_nonpos : P.radius * P.gradientCurvature ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos P.radius_pos.le h_curv
          exact mul_nonpos_of_nonpos_of_nonneg hradius_curv_nonpos (by nlinarith [hτ])
        have hnorm_cube_pos : 0 < ‖P.gradient‖ ^ (3 : ℕ) := pow_pos hnorm_pos _
        nlinarith
      have hden_nonneg : 0 ≤ 2 * ‖P.gradient‖ ^ (2 : ℕ) := by
        have hnorm_sq_pos : 0 < ‖P.gradient‖ ^ (2 : ℕ) := pow_pos hnorm_pos _
        nlinarith
      have hdiff_nonneg :
          0 ≤ P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
            P.predictedReduction (τ • P.gradientBoundaryStep) := by
        rw [hboundary_formula τ]
        exact div_nonneg
          (mul_nonneg (mul_nonneg P.radius_pos.le (sub_nonneg.mpr hτ_le_one)) hfactor_nonneg)
          hden_nonneg
      rw [hτk_eq]
      linarith
    · have h_curv_pos : 0 < P.gradientCurvature := lt_of_not_ge h_curv
      let ρ : ℝ := (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)
      have hρ_pos : 0 < ρ := by
        unfold ρ
        exact div_pos (pow_pos hnorm_pos _) (mul_pos P.radius_pos h_curv_pos)
      by_cases hρ_le_one : ρ ≤ 1
      · have hτk_eq : P.cauchyPointScale = ρ := by
          rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos, min_eq_left hρ_le_one]
        have hcoeff_pos : 0 < (P.radius * ‖P.gradient‖) / (2 * ρ) := by
          have hnum_pos : 0 < P.radius * ‖P.gradient‖ := mul_pos P.radius_pos hnorm_pos
          have hden_pos : 0 < 2 * ρ := by nlinarith
          exact div_pos hnum_pos hden_pos
        have hsquare_formula (u : ℝ) :
            P.predictedReduction (ρ • P.gradientBoundaryStep) -
                P.predictedReduction (u • P.gradientBoundaryStep) =
              ((P.radius * ‖P.gradient‖) / (2 * ρ)) * (u - ρ) ^ (2 : ℕ) := by
          rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad ρ,
            P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
          unfold ρ
          field_simp [ρ, pow_two, hnorm_pos.ne', (ne_of_gt P.radius_pos), h_curv_pos.ne']
          ring_nf
        have hdiff_nonneg :
            0 ≤ P.predictedReduction (ρ • P.gradientBoundaryStep) -
              P.predictedReduction (τ • P.gradientBoundaryStep) := by
          rw [hsquare_formula τ]
          exact mul_nonneg hcoeff_pos.le (sq_nonneg _)
        rw [hτk_eq]
        linarith
      · have hρ_gt_one : 1 < ρ := lt_of_not_ge hρ_le_one
        have hτk_eq : P.cauchyPointScale = 1 := by
          rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos,
            min_eq_right (le_of_lt hρ_gt_one)]
        have hboundary_formula (u : ℝ) :
            P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
                P.predictedReduction (u • P.gradientBoundaryStep) =
              P.radius * (1 - u) *
                  (2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + u)) /
                (2 * ‖P.gradient‖ ^ (2 : ℕ)) := by
          rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad (1 : ℝ),
            P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
          field_simp [pow_two, hnorm_pos.ne']
          ring
        have hρ_bound : P.radius * P.gradientCurvature < ‖P.gradient‖ ^ (3 : ℕ) := by
          have hden_pos : 0 < P.radius * P.gradientCurvature := mul_pos P.radius_pos h_curv_pos
          unfold ρ at hρ_gt_one
          rcases (one_lt_div_iff).mp hρ_gt_one with hpos | hneg
          · exact hpos.2
          · linarith
        have hfactor_nonneg :
            0 ≤ 2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + τ) := by
          have hone_add_le : 1 + τ ≤ 2 := by nlinarith
          have hcurv_coeff_nonneg : 0 ≤ P.radius * P.gradientCurvature := by
            exact mul_nonneg P.radius_pos.le h_curv_pos.le
          have hcurv_scaled_le :
              P.radius * P.gradientCurvature * (1 + τ) ≤
                P.radius * P.gradientCurvature * 2 := by
            exact mul_le_mul_of_nonneg_left hone_add_le hcurv_coeff_nonneg
          have hscaled_lt :
              P.radius * P.gradientCurvature * (1 + τ) < 2 * ‖P.gradient‖ ^ (3 : ℕ) := by
            have hscaled_lt' : P.radius * P.gradientCurvature * 2 < 2 * ‖P.gradient‖ ^ (3 : ℕ) := by
              nlinarith [hρ_bound]
            exact lt_of_le_of_lt hcurv_scaled_le hscaled_lt'
          have hfactor_pos :
              0 < 2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + τ) := by
            nlinarith [hscaled_lt]
          exact hfactor_pos.le
        have hden_nonneg : 0 ≤ 2 * ‖P.gradient‖ ^ (2 : ℕ) := by
          have hnorm_sq_pos : 0 < ‖P.gradient‖ ^ (2 : ℕ) := pow_pos hnorm_pos _
          nlinarith
        have hdiff_nonneg :
            0 ≤ P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
              P.predictedReduction (τ • P.gradientBoundaryStep) := by
          rw [hboundary_formula τ]
          exact div_nonneg
            (mul_nonneg (mul_nonneg P.radius_pos.le (sub_nonneg.mpr hτ_le_one)) hfactor_nonneg)
            hden_nonneg
        rw [hτk_eq]
        linarith
  -- Convert the predicted-reduction comparison back to the quadratic-model comparison.
  rw [TrustRegionSubproblem.predictedReduction_eq,
    TrustRegionSubproblem.predictedReduction_eq] at hpred
  linarith

/-- The chosen Cauchy point minimizes the quadratic model over the feasible nonnegative
gradient ray, including the singleton ray when the gradient vanishes. -/
theorem TrustRegionSubproblem.cauchyPoint_isCauchyPointOnGradientRay
    (P : TrustRegionSubproblem n) :
    P.IsCauchyPointOnGradientRay P.cauchyPoint := by
  rw [TrustRegionSubproblem.isCauchyPointOnGradientRay_iff]
  by_cases h_grad : P.gradient = 0
  · have hstep : P.gradientBoundaryStep = 0 := P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad
    have hcauchy : P.cauchyPoint = 0 := by
      -- When the gradient vanishes, both the boundary step and the Cauchy point collapse to `0`.
      simp [TrustRegionSubproblem.cauchyPoint, hstep]
    refine ⟨?_, 0, le_rfl, ?_, ?_⟩
    · rw [hcauchy, TrustRegionSubproblem.mem_feasibleSet_iff]
      simpa using P.radius_pos.le
    · simp [hcauchy, hstep]
    · intro s hs_ray hs_feasible
      rcases hs_ray with ⟨τ, hτ, rfl⟩
      -- The whole feasible gradient ray is just `{0}` in the degenerate branch.
      simp [hcauchy, hstep]
  · have hτk_nonneg : 0 ≤ P.cauchyPointScale := P.cauchyPointScale_nonneg
    have hτk_le_one : P.cauchyPointScale ≤ 1 := P.cauchyPointScale_le_one
    refine ⟨?_, P.cauchyPointScale, hτk_nonneg, rfl, ?_⟩
    · -- The stored Cauchy scale stays in `[0, 1]`, so the scaled boundary step is feasible.
      simpa [TrustRegionSubproblem.cauchyPoint] using
        (P.nonneg_smul_gradientBoundaryStep_mem_feasibleSet_iff h_grad hτk_nonneg).2 hτk_le_one
    · intro s hs_ray hs_feasible
      rcases hs_ray with ⟨τ, hτ, rfl⟩
      -- Reduce the ray minimization to the scalar comparison already proved above.
      simpa [TrustRegionSubproblem.cauchyPoint] using
        P.cauchyPoint_onGradientRay_le_of_feasible h_grad hτ hs_feasible

/-- Expanding the Cauchy point gives `τ_k • s_k^G`. -/
theorem TrustRegionSubproblem.cauchyPoint_eq
    (P : TrustRegionSubproblem n) :
    P.cauchyPoint = P.cauchyPointScale • P.gradientBoundaryStep := by
  -- This is exactly the defining equation of `cauchyPoint`.
  rfl

/-- If `g_k ≠ 0`, the Cauchy point is
`-(τ_k * Δ_k / ‖g_k‖) • g_k`. -/
theorem TrustRegionSubproblem.cauchyPoint_eq_of_ne_zero
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) :
    P.cauchyPoint =
      -((P.cauchyPointScale * P.radius / ‖P.gradient‖) : ℝ) • P.gradient := by
  -- Rewrite the boundary step explicitly and then combine the scalar factors.
  rw [P.cauchyPoint_eq, P.gradientBoundaryStep_eq_of_ne_zero h_grad, smul_smul]
  congr 1
  ring

/-- If `g_kᵀ B_k g_k ≤ 0`, then the Cauchy point is the boundary steepest-descent step `s_k^G`. -/
theorem TrustRegionSubproblem.cauchyPoint_eq_gradientBoundaryStep_of_nonpos_curvature
    (P : TrustRegionSubproblem n) (h_curv : P.gradientCurvature ≤ 0) :
    P.cauchyPoint = P.gradientBoundaryStep := by
  rw [P.cauchyPoint_eq, P.cauchyPointScale_eq_one_of_nonpos_curvature h_curv, one_smul]

/-- For a nonzero gradient `g_k` and nonpositive curvature `g_kᵀ B_k g_k`, the Cauchy point is
the boundary steepest-descent step `-(Δ_k / ‖g_k‖) • g_k`. -/
theorem TrustRegionSubproblem.cauchyPoint_eq_of_nonpos_curvature
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    (h_curv : P.gradientCurvature ≤ 0) :
    P.cauchyPoint = -(P.radius / ‖P.gradient‖) • P.gradient := by
  rw [P.cauchyPoint_eq_gradientBoundaryStep_of_nonpos_curvature h_curv]
  rw [P.gradientBoundaryStep_eq_of_ne_zero h_grad]

/-- Positive gradient curvature `g_kᵀ B_k g_k` forces `g_k ≠ 0`. -/
theorem TrustRegionSubproblem.gradient_ne_zero_of_pos_curvature
    (P : TrustRegionSubproblem n) (h_curv : 0 < P.gradientCurvature) :
    P.gradient ≠ 0 := by
  intro h_grad
  have h_zero : P.gradientCurvature = 0 := by
    simp [TrustRegionSubproblem.gradientCurvature, h_grad]
  exact h_curv.ne' h_zero

/-- If `g_kᵀ B_k g_k > 0`, then the Cauchy point is the boundary steepest-descent step `s_k^G`
scaled by the clipped factor `min (‖g_k‖^3 / (Δ_k * g_kᵀ B_k g_k)) 1`. -/
theorem TrustRegionSubproblem.cauchyPoint_eq_scale_gradientBoundaryStep_of_pos_curvature
    (P : TrustRegionSubproblem n) (h_curv : 0 < P.gradientCurvature) :
    P.cauchyPoint =
      min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 •
        P.gradientBoundaryStep := by
  rw [P.cauchyPoint_eq, P.cauchyPointScale_eq_min_of_pos_curvature h_curv]

/-- If `0 < g_kᵀ B_k g_k`, then `g_k ≠ 0` and the Cauchy point is
`-(min (‖g_k‖^3 / (Δ_k * g_kᵀ B_k g_k)) 1 * Δ_k / ‖g_k‖) • g_k`. -/
theorem TrustRegionSubproblem.cauchyPoint_eq_of_pos_curvature
    (P : TrustRegionSubproblem n)
    (h_curv : 0 < P.gradientCurvature) :
    P.cauchyPoint =
      -(min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 *
          P.radius / ‖P.gradient‖) •
        P.gradient := by
  have h_grad : P.gradient ≠ 0 := P.gradient_ne_zero_of_pos_curvature h_curv
  rw [P.cauchyPoint_eq_of_ne_zero h_grad]
  rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv]

/-- A normalized steepest-descent step with length `t` is feasible when the gradient is
nonzero and `0 ≤ t ≤ P.radius`. -/
lemma TrustRegionSubproblem.gradientTrialStep_mem_feasibleSet
    (P : TrustRegionSubproblem n) (hgrad : P.gradient ≠ 0) {t : ℝ}
    (ht0 : 0 ≤ t) (htΔ : t ≤ P.radius) :
    (-((t / ‖P.gradient‖) : ℝ) • P.gradient : EuclideanSpace ℝ (Fin n)) ∈ P.feasibleSet := by
  rw [TrustRegionSubproblem.mem_feasibleSet_iff, norm_smul, norm_neg,
    Real.norm_of_nonneg (div_nonneg ht0 (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hgrad)]
  exact htΔ

/-- The predicted reduction along the normalized steepest-descent ray is the linear
gradient pairing minus the quadratic curvature term, for every real length parameter. -/
lemma TrustRegionSubproblem.predictedReduction_gradientTrialStep_eq
    (P : TrustRegionSubproblem n) (t : ℝ) :
    P.predictedReduction (-((t / ‖P.gradient‖) : ℝ) • P.gradient) =
      (t / ‖P.gradient‖) * dotProduct P.gradient.ofLp P.gradient.ofLp -
        (1 / 2 : ℝ) * (t / ‖P.gradient‖) ^ 2 * P.gradientCurvature := by
  calc
    P.predictedReduction (-((t / ‖P.gradient‖) : ℝ) • P.gradient) =
        -dotProduct P.gradient.ofLp ((-((t / ‖P.gradient‖) : ℝ) • P.gradient).ofLp) -
          (1 / 2 : ℝ) * dotProduct ((-((t / ‖P.gradient‖) : ℝ) • P.gradient).ofLp)
            (P.hessianApprox.mulVec ((-((t / ‖P.gradient‖) : ℝ) • P.gradient).ofLp)) := by
      simp [TrustRegionSubproblem.predictedReduction_eq, TrustRegionSubproblem.quadraticModel_eq]
      ring
    _ = (t / ‖P.gradient‖) * dotProduct P.gradient.ofLp P.gradient.ofLp -
        (1 / 2 : ℝ) * (t / ‖P.gradient‖) ^ 2 * P.gradientCurvature := by
      rw [WithLp.ofLp_smul, dotProduct_smul, Matrix.mulVec_smul, dotProduct_smul]
      simp [TrustRegionSubproblem.gradientCurvature, pow_two, mul_left_comm, mul_comm,
        smul_dotProduct]

open scoped Matrix.Norms.L2Operator in
/-- The gradient curvature `gᵀ B g` is bounded above by the Euclidean Hessian operator
norm times the squared gradient norm. -/
lemma TrustRegionSubproblem.gradientCurvature_le_operatorNorm_mul_norm_sq
    (P : TrustRegionSubproblem n) :
    P.gradientCurvature ≤ P.hessianOperatorNorm * ‖P.gradient‖ ^ 2 := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) P.hessianApprox
  have hinner : P.gradientCurvature = inner ℝ P.gradient (T P.gradient) := by
    simpa [T, TrustRegionSubproblem.gradientCurvature] using
      (Matrix.inner_toEuclideanCLM P.hessianApprox P.gradient P.gradient).symm
  calc
    P.gradientCurvature = inner ℝ P.gradient (T P.gradient) := hinner
    _ ≤ ‖P.gradient‖ * ‖T P.gradient‖ := real_inner_le_norm _ _
    _ ≤ ‖P.gradient‖ * (‖T‖ * ‖P.gradient‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm P.gradient) (norm_nonneg _)
    _ = ‖T‖ * ‖P.gradient‖ ^ 2 := by ring
    _ = P.hessianOperatorNorm * ‖P.gradient‖ ^ 2 := by
      simp [T, TrustRegionSubproblem.hessianOperatorNorm_eq, Matrix.l2_opNorm_toEuclideanCLM]

/-- For a nonzero gradient, strictly positive curvature along it forces the Hessian
operator norm to be strictly positive. -/
private lemma TrustRegionSubproblem.hessianOperatorNorm_pos_of_pos_gradientCurvature
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    (h_curv : 0 < P.gradientCurvature) :
    0 < P.hessianOperatorNorm := by
  by_contra! h_norm
  have hnorm_sq_pos : 0 < ‖P.gradient‖ ^ (2 : ℕ) :=
    pow_pos (norm_pos_iff.mpr h_grad) _
  have h_le_zero : P.gradientCurvature ≤ 0 :=
    P.gradientCurvature_le_operatorNorm_mul_norm_sq.trans
      (mul_nonpos_of_nonpos_of_nonneg h_norm hnorm_sq_pos.le)
  exact (not_lt_of_ge h_le_zero) h_curv

/-- For a nonzero gradient with nonpositive curvature, the Cauchy point is the boundary
steepest-descent step and its predicted reduction is at least the radius times the gradient norm. -/
private lemma TrustRegionSubproblem.cauchyPointReduction_ge_radius_mul_norm_of_curvature_nonpos
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    (h_curv : P.gradientCurvature ≤ 0) :
    P.predictedReduction P.cauchyPoint ≥ P.radius * ‖P.gradient‖ := by
  have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
  have hquadratic_nonpos :
      (1 / 2 : ℝ) * (P.radius / ‖P.gradient‖) ^ (2 : ℕ) * P.gradientCurvature ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) h_curv
  have hlinear :
      (P.radius / ‖P.gradient‖) * ‖P.gradient‖ ^ (2 : ℕ) = P.radius * ‖P.gradient‖ := by
    field_simp [hnorm_pos.ne']
  rw [P.cauchyPoint_eq_of_ne_zero h_grad,
    P.cauchyPointScale_eq_one_of_nonpos_curvature h_curv, one_mul,
    P.predictedReduction_eq_negGradientStep, hlinear]
  simpa only [sub_zero] using sub_le_sub_left hquadratic_nonpos (P.radius * ‖P.gradient‖)

/-- For a nonzero gradient and positive curvature, if the unconstrained ray minimizer is within
the trust region, including its boundary, the Cauchy point takes that minimizer. Its predicted
reduction is at least half the gradient norm times the smaller of the radius and the
gradient norm divided by the Hessian operator norm. -/
private lemma TrustRegionSubproblem.cauchyPointReductionBound_of_ratio_le_one
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    (h_curv : 0 < P.gradientCurvature)
    (hratio : (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature) ≤ 1) :
    P.predictedReduction P.cauchyPoint ≥
      (1 / 2 : ℝ) * ‖P.gradient‖ *
        min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
  have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
  have hnorm_op_pos : 0 < P.hessianOperatorNorm :=
    P.hessianOperatorNorm_pos_of_pos_gradientCurvature h_grad h_curv
  have hnormSq_curv :
      P.cauchyPointScale * P.radius / ‖P.gradient‖ =
        ‖P.gradient‖ ^ (2 : ℕ) / P.gradientCurvature := by
    rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv, min_eq_left hratio]
    field_simp [hnorm_pos.ne', P.radius_pos.ne', h_curv.ne']
  have hcurv_scaled :=
    mul_le_mul_of_nonneg_left P.gradientCurvature_le_operatorNorm_mul_norm_sq
      (sq_nonneg ‖P.gradient‖)
  calc
    (1 / 2 : ℝ) * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)
      ≤ (1 / 2 : ℝ) * ‖P.gradient‖ * (‖P.gradient‖ / P.hessianOperatorNorm) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (by norm_num) hnorm_pos.le)
    _ = ((1 / 2 : ℝ) * ‖P.gradient‖ ^ (2 : ℕ)) / P.hessianOperatorNorm := by ring
    _ ≤ ((1 / 2 : ℝ) * ‖P.gradient‖ ^ (4 : ℕ)) / P.gradientCurvature := by
        apply (div_le_div_iff₀ hnorm_op_pos h_curv).2
        nlinarith only [hcurv_scaled]
    _ = P.predictedReduction P.cauchyPoint := by
        rw [P.cauchyPoint_eq_of_ne_zero h_grad, hnormSq_curv,
          P.predictedReduction_eq_negGradientStep]
        field_simp [h_curv.ne']
        ring

/-- For a nonzero gradient and positive curvature, if the unconstrained ray minimizer lies
beyond the radius, the Cauchy point is the boundary step. Its predicted reduction is at
least half the gradient norm times the smaller of the radius and the gradient norm divided
by the Hessian operator norm. -/
private lemma TrustRegionSubproblem.cauchyPointReductionBound_of_one_lt_ratio
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    (h_curv : 0 < P.gradientCurvature)
    (hratio : 1 < (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) :
    P.predictedReduction P.cauchyPoint ≥
      (1 / 2 : ℝ) * ‖P.gradient‖ *
        min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
  have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
  have hlinear :
      (P.radius / ‖P.gradient‖) * ‖P.gradient‖ ^ (2 : ℕ) = P.radius * ‖P.gradient‖ := by
    field_simp [hnorm_pos.ne']
  have hratio_bound : P.radius * P.gradientCurvature < ‖P.gradient‖ ^ (3 : ℕ) := by
    simpa only [one_mul] using (lt_div_iff₀ (mul_pos P.radius_pos h_curv)).1 hratio
  have hratio_scaled := mul_lt_mul_of_pos_left hratio_bound P.radius_pos
  have hquadratic_bound :
      (1 / 2 : ℝ) * (P.radius / ‖P.gradient‖) ^ (2 : ℕ) * P.gradientCurvature ≤
        (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius := by
    calc
      (1 / 2 : ℝ) * (P.radius / ‖P.gradient‖) ^ (2 : ℕ) * P.gradientCurvature
        = ((1 / 2 : ℝ) * P.radius ^ (2 : ℕ) * P.gradientCurvature) /
            ‖P.gradient‖ ^ (2 : ℕ) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius := by
        apply (div_le_iff₀ (pow_pos hnorm_pos _)).2
        nlinarith only [hratio_scaled.le]
  rw [P.cauchyPoint_eq_of_ne_zero h_grad,
    P.cauchyPointScale_eq_min_of_pos_curvature h_curv, min_eq_right hratio.le, one_mul,
    P.predictedReduction_eq_negGradientStep, hlinear]
  calc
    (1 / 2 : ℝ) * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)
      ≤ (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (by norm_num) hnorm_pos.le)
    _ ≤ P.radius * ‖P.gradient‖ -
        (1 / 2 : ℝ) * (P.radius / ‖P.gradient‖) ^ (2 : ℕ) * P.gradientCurvature := by
        linarith only [hquadratic_bound, mul_comm P.radius ‖P.gradient‖]

/-- The Cauchy point achieves predicted reduction `q(0) - q(s)` at least half the gradient norm
times the smaller of the trust-region radius and the gradient norm divided by the Hessian
operator norm. When the Hessian operator norm is zero, the bound uses the full radius. -/
theorem TrustRegionSubproblem.cauchyPointPredictedReductionLowerBound
    (P : TrustRegionSubproblem n) :
    P.predictedReduction P.cauchyPoint ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
  by_cases h_grad : P.gradient = 0
  · have hcauchy : P.cauchyPoint = 0 := by
      rw [P.cauchyPoint_eq, P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad, smul_zero]
    rw [hcauchy]
    by_cases h_norm : P.hessianOperatorNorm = 0 <;>
      simp [TrustRegionSubproblem.predictedReduction_eq, h_grad, h_norm]
  · by_cases h_curv : P.gradientCurvature ≤ 0
    · have hboundary := P.cauchyPointReduction_ge_radius_mul_norm_of_curvature_nonpos h_grad h_curv
      have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖P.gradient‖ :=
        mul_nonneg (by norm_num) (norm_nonneg _)
      have hhalf : (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius ≤ P.radius * ‖P.gradient‖ := by
        calc
          (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius ≤ ‖P.gradient‖ * P.radius :=
            mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) P.radius_pos.le
          _ = P.radius * ‖P.gradient‖ := mul_comm _ _
      by_cases h_norm : P.hessianOperatorNorm = 0
      · rw [dif_pos h_norm]
        exact hhalf.trans hboundary
      · rw [dif_neg h_norm]
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hhalf_nonneg).trans
          (hhalf.trans hboundary)
    · have h_curv_pos : 0 < P.gradientCurvature := lt_of_not_ge h_curv
      rw [dif_neg (P.hessianOperatorNorm_pos_of_pos_gradientCurvature h_grad h_curv_pos).ne']
      by_cases hratio : (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature) ≤ 1
      · exact P.cauchyPointReductionBound_of_ratio_le_one h_grad h_curv_pos hratio
      · exact P.cauchyPointReductionBound_of_one_lt_ratio h_grad h_curv_pos (lt_of_not_ge hratio)

/-- For every nonnegative real factor `β₂`, the Cauchy-point predicted reduction scaled by
`β₂` is bounded below by the same factor times the Cauchy-point lower bound, using the
full radius when the Hessian operator norm vanishes. -/
theorem TrustRegionSubproblem.cauchyPointPredictedReductionLowerBoundScaled
    (P : TrustRegionSubproblem n) (β₂ : ℝ) (hβ₂ : 0 ≤ β₂) :
    β₂ * P.predictedReduction P.cauchyPoint ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
  have hscale := mul_le_mul_of_nonneg_left P.cauchyPointPredictedReductionLowerBound hβ₂
  by_cases h_norm : P.hessianOperatorNorm = 0 <;>
    simpa [h_norm, mul_assoc, mul_left_comm, mul_comm] using hscale

/-- For a nonzero gradient, the normalized steepest-descent step with parameter `t`
achieves predicted reduction at least `t * ‖g‖ - (1 / 2) * t ^ 2 * ‖B‖₂`. -/
lemma TrustRegionSubproblem.linearMinusQuadratic_le_predictedReduction_gradientTrialStep
    (P : TrustRegionSubproblem n) (hgrad : P.gradient ≠ 0) (t : ℝ) :
    t * ‖P.gradient‖ - (1 / 2 : ℝ) * t ^ 2 * P.hessianOperatorNorm ≤
      P.predictedReduction (-((t / ‖P.gradient‖) : ℝ) • P.gradient) := by
  have hgrad_norm : ‖P.gradient‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  have hdot : dotProduct P.gradient.ofLp P.gradient.ofLp = ‖P.gradient‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq] using
      (EuclideanSpace.inner_eq_star_dotProduct P.gradient P.gradient).symm
  have hlinear : (t / ‖P.gradient‖) * ‖P.gradient‖ ^ 2 = t * ‖P.gradient‖ := by
    field_simp [hgrad_norm]
  have hcoeff_nonneg : 0 ≤ (1 / 2 : ℝ) * (t / ‖P.gradient‖) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hquadratic :
      (1 / 2 : ℝ) * (t / ‖P.gradient‖) ^ 2 * P.gradientCurvature ≤
        (1 / 2 : ℝ) * t ^ 2 * P.hessianOperatorNorm := by
    calc
      (1 / 2 : ℝ) * (t / ‖P.gradient‖) ^ 2 * P.gradientCurvature ≤
          (1 / 2 : ℝ) * (t / ‖P.gradient‖) ^ 2 *
            (P.hessianOperatorNorm * ‖P.gradient‖ ^ 2) :=
        mul_le_mul_of_nonneg_left P.gradientCurvature_le_operatorNorm_mul_norm_sq hcoeff_nonneg
      _ = (1 / 2 : ℝ) * t ^ 2 * P.hessianOperatorNorm := by
        field_simp [hgrad_norm]
  rw [P.predictedReduction_gradientTrialStep_eq, hdot, hlinear]
  exact sub_le_sub_left hquadratic _

open scoped Matrix.Norms.L2Operator in
/-- At the smaller of the trust-region radius and the gradient norm divided by the nonzero
Hessian operator norm, the linear-minus-quadratic estimate retains at least half its linear
term. -/
private lemma TrustRegionSubproblem.halfGradientMinRadiusQuotient_le_trialLowerBound
    (P : TrustRegionSubproblem n) (hB : P.hessianOperatorNorm ≠ 0) :
    let t := min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)
    (1 / 2 : ℝ) * ‖P.gradient‖ * t ≤
      t * ‖P.gradient‖ - (1 / 2 : ℝ) * t ^ 2 * P.hessianOperatorNorm := by
  let t := min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)
  change (1 / 2 : ℝ) * ‖P.gradient‖ * t ≤
    t * ‖P.gradient‖ - (1 / 2 : ℝ) * t ^ 2 * P.hessianOperatorNorm
  have hBnonneg : 0 ≤ P.hessianOperatorNorm := by
    rw [P.hessianOperatorNorm_eq]
    exact norm_nonneg _
  have hBpos : 0 < P.hessianOperatorNorm := lt_of_le_of_ne hBnonneg (Ne.symm hB)
  have ht0 : 0 ≤ t := le_min P.radius_pos.le (div_nonneg (norm_nonneg _) hBnonneg)
  have hscaled : t * P.hessianOperatorNorm ≤ ‖P.gradient‖ :=
    (le_div_iff₀ hBpos).mp (min_le_right _ _)
  nlinarith only [mul_le_mul_of_nonneg_left hscaled ht0]

open scoped Matrix.Norms.L2Operator in
/-- An exact solution of a Euclidean trust-region subproblem achieves predicted reduction at
least half the gradient norm times the smaller of the radius and the gradient norm divided by
the Hessian operator norm. When the Hessian operator norm vanishes, the bound uses the full
radius. -/
theorem TrustRegionSubproblem.predictedReduction_ge_cauchyBound
    (P : TrustRegionSubproblem n) (sk : EuclideanSpace ℝ (Fin n))
    (hsol : P.IsSolution sk) :
    P.predictedReduction sk ≥
      if P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) := by
  by_cases hgrad : P.gradient = 0
  · have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ P.feasibleSet := by
      rw [TrustRegionSubproblem.mem_feasibleSet_iff]
      simpa using P.radius_pos.le
    have hpred : 0 ≤ P.predictedReduction sk := by
      simpa [TrustRegionSubproblem.predictedReduction_eq] using
        P.predictedReduction_le_of_isSolution hsol hzero
    simpa [hgrad] using hpred
  · by_cases hB : P.hessianOperatorNorm = 0
    · have hfeas := P.gradientTrialStep_mem_feasibleSet hgrad P.radius_pos.le le_rfl
      have hcompare := P.predictedReduction_le_of_isSolution hsol hfeas
      have hlower := P.linearMinusQuadratic_le_predictedReduction_gradientTrialStep hgrad P.radius
      have hbranch : (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius ≤
          P.radius * ‖P.gradient‖ - (1 / 2 : ℝ) * P.radius ^ 2 * P.hessianOperatorNorm := by
        rw [hB]
        nlinarith only [mul_nonneg P.radius_pos.le (norm_nonneg P.gradient)]
      rw [if_pos hB]
      exact hbranch.trans (hlower.trans hcompare)
    · let t := min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)
      have hBnonneg : 0 ≤ P.hessianOperatorNorm := by
        rw [P.hessianOperatorNorm_eq]
        exact norm_nonneg _
      have ht0 : 0 ≤ t := le_min P.radius_pos.le (div_nonneg (norm_nonneg _) hBnonneg)
      have htΔ : t ≤ P.radius := min_le_left _ _
      have hfeas := P.gradientTrialStep_mem_feasibleSet hgrad ht0 htΔ
      have hcompare := P.predictedReduction_le_of_isSolution hsol hfeas
      have hlower := P.linearMinusQuadratic_le_predictedReduction_gradientTrialStep hgrad t
      have hbranch : (1 / 2 : ℝ) * ‖P.gradient‖ * t ≤
          t * ‖P.gradient‖ - (1 / 2 : ℝ) * t ^ 2 * P.hessianOperatorNorm :=
        P.halfGradientMinRadiusQuotient_le_trialLowerBound hB
      rw [if_neg hB]
      exact hbranch.trans (hlower.trans hcompare)

/-- The Cauchy point has model value at most that of the zero step, which is feasible
and belongs to the negative gradient ray. -/
theorem TrustRegionSubproblem.quadraticModel_cauchyPoint_le_quadraticModel_zero
    (P : TrustRegionSubproblem n) :
    P.quadraticModel P.cauchyPoint ≤ P.quadraticModel 0 := by
  rcases P.cauchyPoint_isCauchyPointOnGradientRay with ⟨_, hmin⟩
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ P.gradientRayFeasibleSet := by
    refine ⟨?_, ?_⟩
    · rw [TrustRegionSubproblem.mem_feasibleSet_iff]
      simpa using P.radius_pos.le
    · refine ⟨0, le_rfl, by simp⟩
  -- The Cauchy point minimizes the quadratic model on the feasible gradient ray,
  -- and that ray contains `0`.
  exact (isMinOn_iff.mp hmin) 0 hzero_mem

/-- The trust-region quadratic model is nonincreasing along the segment from
zero to the Cauchy point, parametrized by `τ ∈ [0, 1]`. -/
theorem TrustRegionSubproblem.quadraticModel_antitoneOn_cauchy_ray
    (P : TrustRegionSubproblem n) :
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (τ • P.cauchyPoint)) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  by_cases h_grad : P.gradient = 0
  · have hcauchy : P.cauchyPoint = 0 := by
      -- The Cauchy ray collapses to the origin when the gradient vanishes.
      rw [P.cauchyPoint_eq, P.gradientBoundaryStep_eq_zero_of_eq_zero h_grad, smul_zero]
    simp [hcauchy]
  · let ua : ℝ := a * P.cauchyPointScale
    let ub : ℝ := b * P.cauchyPointScale
    have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
    have hscale_nonneg : 0 ≤ P.cauchyPointScale := P.cauchyPointScale_nonneg
    have hua_nonneg : 0 ≤ ua := by
      exact mul_nonneg ha.1 hscale_nonneg
    have hub_nonneg : 0 ≤ ub := by
      exact mul_nonneg hb.1 hscale_nonneg
    have huab : ua ≤ ub := by
      exact mul_le_mul_of_nonneg_right hab hscale_nonneg
    have hub_le_scale : ub ≤ P.cauchyPointScale := by
      simpa [ub] using mul_le_mul_of_nonneg_right hb.2 hscale_nonneg
    have hpred_mono :
        P.predictedReduction (ua • P.gradientBoundaryStep) ≤
          P.predictedReduction (ub • P.gradientBoundaryStep) := by
      by_cases h_curv : P.gradientCurvature ≤ 0
      · have hdiff_formula (u v : ℝ) :
            P.predictedReduction (v • P.gradientBoundaryStep) -
                P.predictedReduction (u • P.gradientBoundaryStep) =
              P.radius * (v - u) *
                  (2 * ‖P.gradient‖ ^ (3 : ℕ) -
                    P.radius * P.gradientCurvature * (u + v)) /
                (2 * ‖P.gradient‖ ^ (2 : ℕ)) := by
          rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad v,
            P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
          field_simp [pow_two, hnorm_pos.ne']
          ring
        have hcurv_scaled_nonpos :
            P.radius * P.gradientCurvature * (ua + ub) ≤ 0 := by
          have hradius_curv_nonpos : P.radius * P.gradientCurvature ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos P.radius_pos.le h_curv
          exact
            mul_nonpos_of_nonpos_of_nonneg hradius_curv_nonpos
              (add_nonneg hua_nonneg hub_nonneg)
        have hfactor_nonneg :
            0 ≤ 2 * ‖P.gradient‖ ^ (3 : ℕ) -
              P.radius * P.gradientCurvature * (ua + ub) := by
          have hnorm_cube_nonneg : 0 ≤ 2 * ‖P.gradient‖ ^ (3 : ℕ) := by
            positivity
          nlinarith
        have hdiff_nonneg :
            0 ≤ P.predictedReduction (ub • P.gradientBoundaryStep) -
              P.predictedReduction (ua • P.gradientBoundaryStep) := by
          rw [hdiff_formula ua ub]
          exact div_nonneg
            (mul_nonneg (mul_nonneg P.radius_pos.le (sub_nonneg.mpr huab)) hfactor_nonneg)
            (by positivity)
        linarith
      · let ρ : ℝ := (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)
        have h_curv_pos : 0 < P.gradientCurvature := lt_of_not_ge h_curv
        have hρ_pos : 0 < ρ := by
          unfold ρ
          exact div_pos (pow_pos hnorm_pos _) (mul_pos P.radius_pos h_curv_pos)
        have hscale_le_rho : P.cauchyPointScale ≤ ρ := by
          rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos]
          exact min_le_left _ _
        have hub_le_rho : ub ≤ ρ := le_trans hub_le_scale hscale_le_rho
        have hua_le_rho : ua ≤ ρ := le_trans huab hub_le_rho
        have hpred_rho_form (u : ℝ) :
            P.predictedReduction (u • P.gradientBoundaryStep) =
              P.radius * ‖P.gradient‖ * u -
                ((P.radius * ‖P.gradient‖) / (2 * ρ)) * u ^ (2 : ℕ) := by
          rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
          unfold ρ
          field_simp [ρ, pow_two, hnorm_pos.ne', (ne_of_gt P.radius_pos), h_curv_pos.ne']

        have hdiff_formula (u v : ℝ) :
            P.predictedReduction (v • P.gradientBoundaryStep) -
                P.predictedReduction (u • P.gradientBoundaryStep) =
              ((P.radius * ‖P.gradient‖) / (2 * ρ)) * (v - u) * (2 * ρ - u - v) := by
          rw [hpred_rho_form u, hpred_rho_form v]
          field_simp [hρ_pos.ne']
          ring
        have hcoeff_nonneg : 0 ≤ (P.radius * ‖P.gradient‖) / (2 * ρ) := by
          exact div_nonneg (mul_nonneg P.radius_pos.le hnorm_pos.le) (by positivity)
        have htail_nonneg : 0 ≤ 2 * ρ - ua - ub := by
          nlinarith
        have hdiff_nonneg :
            0 ≤ P.predictedReduction (ub • P.gradientBoundaryStep) -
              P.predictedReduction (ua • P.gradientBoundaryStep) := by
          rw [hdiff_formula ua ub]
          exact mul_nonneg (mul_nonneg hcoeff_nonneg (sub_nonneg.mpr huab)) htail_nonneg
        linarith
    -- Convert the ray comparison back from predicted reduction to the quadratic model.
    have hmodel_ray :
        P.quadraticModel (ub • P.gradientBoundaryStep) ≤ P.quadraticModel (ua • P.gradientBoundaryStep) := by
      have hpred_model := hpred_mono
      simp only [TrustRegionSubproblem.predictedReduction_eq] at hpred_model
      linarith
    simpa [ua, ub, P.cauchyPoint_eq, smul_smul] using hmodel_ray
