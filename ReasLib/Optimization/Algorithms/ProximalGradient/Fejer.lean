/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
public import ReasLib.Analysis.MetricSpace.Fejer
import ReasLib.Optimization.Proximal.Optimality

/-!
# Fejér monotonicity of convex proximal gradient

For a convex composite smooth problem, a proximal-gradient step taken with the constant
curvature rule or B2 backtracking does not increase the squared distance to any
minimizer. Applying this one-step inequality along the trajectory gives Fejér
monotonicity with respect to the optimal set.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {x : ℕ → E} {L : ℕ → PosReal}

/-- Under the constant `Lf` or B2 backtracking rule, each step of a convex proximal-gradient
trajectory weakly decreases the squared distance to every optimizer in `XStar`. -/
theorem ProximalGradient.sqdist_step_le
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤ ‖x k - xStar‖ ^ (2 : ℕ) := by
  let xk := x k
  let xNext := x (k + 1)
  let gradk := ∇ (fun z ↦ (f z).toReal) xk
  let step : E := xk - xNext
  let target : E := xStar - xNext
  have hxk_int :
      xk ∈ interior (effective_domain f) := by
    simpa [xk] using (is_proximal_gradient_trajectory_step htraj k).1
  have hstep :
      xNext ∈ prox[((((1 / L k : PosReal) : EReal) • g))]
        (xk - (1 / (L k : ℝ)) • gradk) := by
    simpa [xk, xNext, gradk, proximal_gradient_step] using
      (is_proximal_gradient_trajectory_step htraj k).2
  have hxStar_eff_g :
      xStar ∈ effective_domain g :=
    hproblem.mem_effective_domain_g_of_mem_optimalSet hxStar
  have hxStar_eff_f :
      xStar ∈ effective_domain f := by
    exact interior_subset
      (hproblem.g_effective_domain_subset_interior_f_effective_domain hxStar_eff_g)
  rcases scaled_proximal_support_of_mem g hproblem.g_proper hproblem.g_convex (1 / L k) hstep with
    ⟨hxNext_eff_g, hprox_support⟩
  have hxNext_eff_f :
      xNext ∈ effective_domain f := by
    exact interior_subset
      (hproblem.g_effective_domain_subset_interior_f_effective_domain hxNext_eff_g)
  have hxStar_f_val :
      f xStar = (((f xStar).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxStar_eff_f).ne
        (hproblem.f_ne_bot xStar)).symm
  have hxNext_f_val :
      f xNext = (((f xNext).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxNext_eff_f).ne
        (hproblem.f_ne_bot xNext)).symm
  have hxStar_g_val :
      g xStar = (((g xStar).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxStar_eff_g).ne
        (hproblem.g_proper.ne_bot xStar)).symm
  have hxNext_g_val :
      g xNext = (((g xNext).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxNext_eff_g).ne
        (hproblem.g_proper.ne_bot xNext)).symm
  have hxk_diff :
      DifferentiableAt ℝ (fun z ↦ (f z).toReal) xk := by
    exact
      (is_l_smooth_on_iff.mp hproblem.f_toReal_smooth_on_interior_effective_domain).1 _ hxk_int
  have hsupport :
      (f xStar).toReal ≥ (f xk).toReal + inner ℝ gradk (xStar - xk) := by
    -- Convexity of `f` controls the smooth linearization at the current iterate.
    exact hproblem.f_toReal_firstOrder (interior_subset hxk_int) hxk_diff hxStar_eff_f
  have hupper_real :
      (f xNext).toReal ≤
        (f xk).toReal +
          inner ℝ gradk (xNext - xk) +
          ((L k : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) := by
    -- The stepsize rule supplies the quadratic upper model at the realized successor.
    have hupper := hproblem.upper_model_of_constantOrBacktrackingB2Rule htraj hrule k
    change f xNext ≤
      (((f xk).toReal + inner ℝ gradk (xNext - xk) +
        ((L k : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) : ℝ) : EReal) at hupper
    rw [hxNext_f_val] at hupper
    exact EReal.coe_le_coe_iff.mp hupper
  have hopt_real :
      (f xStar).toReal + (g xStar).toReal ≤ (f xNext).toReal + (g xNext).toReal := by
    -- Optimality of `xStar` makes its objective value a lower bound for every iterate value.
    have hoptE :
        (f + g) xStar ≤ (f + g) xNext := by
      rw [hproblem.objective_eq_optimalValue_of_mem_optimalSet hxStar]
      exact hproblem.optimal_value_isGLB.1 ⟨xNext, rfl⟩
    simp only [Pi.add_apply] at hoptE
    rw [hxStar_f_val, hxStar_g_val, hxNext_f_val, hxNext_g_val,
      ← EReal.coe_add, ← EReal.coe_add] at hoptE
    exact EReal.coe_le_coe_iff.mp hoptE
  have hgrad_gap :
      (g xStar).toReal - (g xNext).toReal + inner ℝ gradk target ≤
        ((L k : ℝ) / 2) * ‖step‖ ^ (2 : ℕ) := by
    -- The optimality gap is controlled by the smooth upper model plus the convex support bound.
    have hgrad_split :
        inner ℝ gradk target =
          inner ℝ gradk (xStar - xk) - inner ℝ gradk (xNext - xk) := by
      dsimp [target, xk, xNext, gradk]
      rw [show xStar - x (k + 1) = (xStar - x k) - (x (k + 1) - x k) by abel]
      rw [inner_sub_right]
    have hstep_norm :
        ‖xNext - xk‖ ^ (2 : ℕ) = ‖step‖ ^ (2 : ℕ) := by
      dsimp [step, xk, xNext]
      rw [norm_sub_rev]
    rw [hgrad_split]
    have hsupport' :
        (f xk).toReal + inner ℝ gradk (xStar - xk) ≤ (f xStar).toReal := by
      linarith
    have hupper' :
        (f xNext).toReal - (((L k : ℝ) / 2) * ‖step‖ ^ (2 : ℕ)) ≤
          (f xk).toReal + inner ℝ gradk (xNext - xk) := by
      have hupper_real' :
          (f xNext).toReal ≤
            (f xk).toReal +
              inner ℝ gradk (xNext - xk) +
              ((L k : ℝ) / 2) * ‖step‖ ^ (2 : ℕ) := by
        rw [← hstep_norm]
        exact hupper_real
      linarith
    nlinarith [hopt_real, hsupport', hupper']
  have hprox_support_real :
      (L k : ℝ) * inner ℝ step target - inner ℝ gradk target ≤
        (g xStar).toReal - (g xNext).toReal := by
    -- Descale the proximal support inequality at the forward point.
    have hsupportE := hprox_support xStar hxStar_eff_g
    rw [hxStar_g_val, hxNext_g_val] at hsupportE
    have hsupport_real0 :
        inner ℝ
            ((1 / (1 / L k : PosReal) : ℝ) •
              ((xk - (1 / (L k : ℝ)) • gradk) - xNext))
            target ≤
          (g xStar).toReal - (g xNext).toReal := by
      exact EReal.coe_le_coe_iff.mp <| by
        simpa [EReal.coe_sub] using hsupportE
    have hsupport_real1 :
        (L k : ℝ) * inner ℝ (xk - xNext) target ≤
          (g xStar).toReal - (g xNext).toReal + inner ℝ gradk target := by
      have hLinv : (1 / (1 / L k : PosReal) : ℝ) = (L k : ℝ) := by
        simp
      rw [hLinv] at hsupport_real0
      rw [show (xk - (1 / (L k : ℝ)) • gradk) - xNext =
          (xk - xNext) - (1 / (L k : ℝ)) • gradk by abel] at hsupport_real0
      rw [smul_sub, inner_sub_left, real_inner_smul_left] at hsupport_real0
      have hL_ne : (L k : ℝ) ≠ 0 := by
        exact ne_of_gt (PosReal.coe_pos (L k))
      have hsmul_id :
          (L k : ℝ) • ((1 / (L k : ℝ)) • gradk) = gradk := by
        have hcoeff : (L k : ℝ) * (1 / (L k : ℝ)) = 1 := by
          field_simp [hL_ne]
        rw [smul_smul, hcoeff, one_smul]
      rw [hsmul_id] at hsupport_real0
      have hcancel :
          (L k : ℝ) * ((1 / (L k : ℝ)) * inner ℝ gradk target) = inner ℝ gradk target := by
        field_simp [hL_ne]
      nlinarith [hsupport_real0]
    have hL_ne : (L k : ℝ) ≠ 0 := by
      exact ne_of_gt (PosReal.coe_pos (L k))
    have hcancel :
        (L k : ℝ) * ((1 / (L k : ℝ)) * inner ℝ gradk target) = inner ℝ gradk target := by
      field_simp [hL_ne]
    calc
      (L k : ℝ) * inner ℝ step target - inner ℝ gradk target =
          (L k : ℝ) *
              (inner ℝ (xk - xNext) target - (1 / (L k : ℝ)) * inner ℝ gradk target) := by
                dsimp [step]
                rw [mul_sub]
                rw [hcancel]
      _ ≤ (g xStar).toReal - (g xNext).toReal := by
            nlinarith [hsupport_real1]
  have hinner_bound :
      inner ℝ step target ≤ (1 / 2 : ℝ) * ‖step‖ ^ (2 : ℕ) := by
    have hscaled :
        (L k : ℝ) * inner ℝ step target ≤ ((L k : ℝ) / 2) * ‖step‖ ^ (2 : ℕ) := by
      nlinarith [hprox_support_real, hgrad_gap]
    apply (mul_le_mul_iff_of_pos_left (PosReal.coe_pos (L k))).mp
    nlinarith only [hscaled]
  have hsq_aux :
      0 ≤ ‖step‖ ^ (2 : ℕ) - 2 * inner ℝ step target := by
    nlinarith
  have hnorm_id :
      ‖step - target‖ ^ (2 : ℕ) =
        ‖step‖ ^ (2 : ℕ) - 2 * inner ℝ step target + ‖target‖ ^ (2 : ℕ) := by
    simpa [pow_two, two_mul, mul_comm, mul_left_comm, mul_assoc] using
      (norm_sub_sq_real step target)
  have hsq :
      ‖target‖ ^ (2 : ℕ) ≤ ‖step - target‖ ^ (2 : ℕ) := by
    rw [hnorm_id]
    nlinarith
  have hsub : step - target = xk - xStar := by
    dsimp [step, target]
    abel
  rw [hsub] at hsq
  rw [norm_sub_rev (x (k + 1)) xStar]
  exact hsq

/-- A proximal-gradient trajectory for a convex composite smooth problem is Fejér monotone
with respect to the optimizer set `XStar` under the constant `Lf` or B2 backtracking rule.
The accepted quadratic model at the realized successor, affine lower support of the smooth
summand, and optimality of each point of `XStar` give the one-step distance bound. -/
theorem proximal_gradient_fejer_monotonicity
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj) :
    IsFejerMonotoneWithRespectTo x XStar := by
  intro xStar hxStar k
  -- First prove the one-step squared-distance drop against the chosen optimizer.
  have hsq :
      ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤ ‖x k - xStar‖ ^ (2 : ℕ) :=
    ProximalGradient.sqdist_step_le (f := f) (g := g) (XStar := XStar) (FOpt := FOpt)
      (Lf := Lf) htraj hrule hxStar k
  have hnorm :
      ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq
    exact hsq
  simpa [dist_eq_norm] using hnorm

end
