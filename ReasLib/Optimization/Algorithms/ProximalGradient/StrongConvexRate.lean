/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.StrongConvexDescent
public import ReasLib.Optimization.ConditionNumber
public import Mathlib.Data.PNat.Basic
import ReasLib.Analysis.Convergence.GeometricRate

/-!
# Linear rates for strongly convex proximal gradient

For a strongly convex smooth summand and a constant or B2 rule with curvatures
bounded by `α * L_f`, each step contracts the squared distance to a minimizer
by the factor `1 - σ / (α * L_f)`, where `σ` is the strong convexity modulus.
This yields geometric bounds on squared distance and on the composite objective
gap at positive indices. A logarithmic iteration bound gives a sufficient index
for a prescribed positive objective tolerance.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {σ : PosReal} {α : ℝ} {x : ℕ → E} {L : ℕ → PosReal} {xStar : E}

/-- For a composite proximal-gradient trajectory with the sublinear-rate stepsize rule,
the contraction factor `1 - 1 / (α * κ(Lf, σ))` equals `1 - σ / (α * Lf)`. -/
lemma ProximalGradient.contractionFactor_eq_one_sub_ratio
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    1 - 1 / (α * κ(Lf, σ)) = 1 - (σ : ℝ) / (α * (Lf : ℝ)) := by
  have hα_pos : 0 < α :=
    hproblem.sublinearRateStepsizeRule_alpha_pos hrule
  have hLf_pos : 0 < (Lf : ℝ) :=
    hproblem.sublinearRateStepsizeRule_lf_pos hrule
  have hσ_pos : 0 < (σ : ℝ) := σ.2
  -- Expand the condition number and clear the positive denominators.
  rw [condition_number_eq]
  field_simp [hα_pos.ne', hLf_pos.ne', hσ_pos.ne']

/-- For a smooth composite problem with a strongly convex smooth summand on its effective
domain and a constant or B2 proximal-gradient rule with curvatures at most `α * Lf`, each
step contracts squared distance to a minimizer by the factor `1 - 1 / (α * κ(Lf, σ))`. -/
theorem proximal_gradient_strongly_convex_step_distance_sq_le
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun y ↦ (f y).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hL_bound : ∀ k, (L k : ℝ) ≤ α * (Lf : ℝ))
    (hxStar : xStar ∈ XStar)
    (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤
      (1 - 1 / (α * κ(Lf, σ))) * ‖x k - xStar‖ ^ (2 : ℕ) := by
  have hgap_real :
      ((f + g) (x (k + 1))).toReal - FOpt ≤
        (((L k : ℝ) - (σ : ℝ)) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) -
          ((L k : ℝ) / 2) * ‖x (k + 1) - xStar‖ ^ (2 : ℕ) := by
    simpa only [norm_sub_rev xStar (x k), norm_sub_rev xStar (x (k + 1))] using
      ProximalGradient.strongConvex_stepGap_real (hproblem := hproblem)
        hstrong htraj hrule hxStar k
  have hgap_nonneg :
      0 ≤ ((f + g) (x (k + 1))).toReal - FOpt :=
    IsCompositeSmoothMinimizationProblem.nextGap_nonneg hproblem htraj k
  have hcore :
      ((L k : ℝ) / 2) * ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤
        (((L k : ℝ) - (σ : ℝ)) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) := by
    -- Drop the nonnegative objective gap from the left side of the real step-gap inequality.
    nlinarith
  have hLk_pos : 0 < (L k : ℝ) := (L k).2
  have hscaled :
      (L k : ℝ) * ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤
        (((L k : ℝ) - (σ : ℝ)) * ‖x k - xStar‖ ^ (2 : ℕ)) := by
    nlinarith [hcore]
  have hstep_coeff :
      (1 - (σ : ℝ) / (L k : ℝ)) * ‖x k - xStar‖ ^ (2 : ℕ) =
        ((((L k : ℝ) - (σ : ℝ)) * ‖x k - xStar‖ ^ (2 : ℕ)) / (L k : ℝ)) := by
    field_simp [hLk_pos.ne']
  have hstep_real :
      ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤
        (1 - (σ : ℝ) / (L k : ℝ)) * ‖x k - xStar‖ ^ (2 : ℕ) := by
    -- Clear the positive factor `L_k` with a one-sided division step.
    rw [hstep_coeff]
    exact (le_div_iff₀ hLk_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled)
  have hα_pos : 0 < α :=
    hproblem.sublinearRateStepsizeRule_alpha_pos hrule
  have hLf_pos : 0 < (Lf : ℝ) :=
    hproblem.sublinearRateStepsizeRule_lf_pos hrule
  have hcoeff :
      1 - (σ : ℝ) / (L k : ℝ) ≤ 1 - (σ : ℝ) / (α * (Lf : ℝ)) := by
    have hαLf_pos : 0 < α * (Lf : ℝ) := mul_pos hα_pos hLf_pos
    have hrecip :
        (α * (Lf : ℝ))⁻¹ ≤ ((L k : ℝ))⁻¹ := by
      exact (inv_le_inv₀ hαLf_pos hLk_pos).2 (hL_bound k)
    have hfrac :
        (σ : ℝ) / (α * (Lf : ℝ)) ≤ (σ : ℝ) / (L k : ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hrecip σ.2.le
    -- Replace the step-dependent denominator by the uniform upper bound `α L_f`.
    nlinarith
  have hdist_nonneg : 0 ≤ ‖x k - xStar‖ ^ (2 : ℕ) := by
    positivity
  have hstep_uniform :
      ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤
        (1 - (σ : ℝ) / (α * (Lf : ℝ))) * ‖x k - xStar‖ ^ (2 : ℕ) := by
    exact le_trans hstep_real (mul_le_mul_of_nonneg_right hcoeff hdist_nonneg)
  -- Rewrite the coefficient back to the public condition-number notation.
  rw [ProximalGradient.contractionFactor_eq_one_sub_ratio
    (hproblem := hproblem) htraj hrule]
  exact hstep_uniform

/-- For a proximal-gradient trajectory using the sublinear-rate stepsize rule with
curvatures at most `α * Lf` and a strongly convex smooth summand on its effective domain,
the contraction factor `1 - 1 / (α * κ(Lf, σ))` is nonnegative if the initial squared
distance to the chosen minimizer is nonzero. -/
lemma ProximalGradient.contractionFactor_nonneg_of_initial_distance_ne_zero
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun y ↦ (f y).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hL_bound : ∀ n, (L n : ℝ) ≤ α * (Lf : ℝ))
    (hxStar : xStar ∈ XStar)
    (hinit_ne : ‖x 0 - xStar‖ ^ (2 : ℕ) ≠ 0) :
    0 ≤ 1 - 1 / (α * κ(Lf, σ)) := by
  have hstep0 :
      ‖x (0 + 1) - xStar‖ ^ (2 : ℕ) ≤
        (1 - 1 / (α * κ(Lf, σ))) * ‖x 0 - xStar‖ ^ (2 : ℕ) :=
    proximal_gradient_strongly_convex_step_distance_sq_le
      (hproblem := hproblem)
      hstrong
      htraj
      hrule
      hL_bound
      hxStar
      0
  have hdist_nonneg : 0 ≤ ‖x (0 + 1) - xStar‖ ^ (2 : ℕ) := by
    positivity
  have hinit_nonneg : 0 ≤ ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    positivity
  have hinit_pos : 0 < ‖x 0 - xStar‖ ^ (2 : ℕ) :=
    lt_of_le_of_ne hinit_nonneg (Ne.symm hinit_ne)
  -- A negative contraction factor would force the right-hand side below zero.
  by_contra hq_nonneg
  have hq_neg : 1 - 1 / (α * κ(Lf, σ)) < 0 := lt_of_not_ge hq_nonneg
  have hright_neg :
      (1 - 1 / (α * κ(Lf, σ))) * ‖x 0 - xStar‖ ^ (2 : ℕ) < 0 := by
    exact mul_neg_of_neg_of_pos hq_neg hinit_pos
  linarith

/-- For the constant or B2 proximal-gradient rule with curvatures at most `α * Lf` and a
strongly convex smooth summand on its effective domain, the squared distance to a minimizer
at index `k` is bounded by the initial squared distance times `(1 - 1 / (α * κ(Lf, σ))) ^ k`. -/
theorem proximal_gradient_strongly_convex_distance_sq_le_geometric
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun y ↦ (f y).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hL_bound : ∀ k, (L k : ℝ) ≤ α * (Lf : ℝ))
    (hxStar : xStar ∈ XStar)
    (k : ℕ) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      (1 - 1 / (α * κ(Lf, σ))) ^ k * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
  by_cases hinit_zero : ‖x 0 - xStar‖ ^ (2 : ℕ) = 0
  · have hzero_all : ∀ n, ‖x n - xStar‖ ^ (2 : ℕ) = 0 := by
      intro n
      induction n with
      | zero =>
          exact hinit_zero
      | succ n ih =>
          have hstep :
              ‖x (n + 1) - xStar‖ ^ (2 : ℕ) ≤
                (1 - 1 / (α * κ(Lf, σ))) * ‖x n - xStar‖ ^ (2 : ℕ) :=
            proximal_gradient_strongly_convex_step_distance_sq_le
              (hproblem := hproblem)
              hstrong
              htraj
              hrule
              hL_bound
              hxStar
              n
          rw [ih] at hstep
          have hdist_nonneg : 0 ≤ ‖x (n + 1) - xStar‖ ^ (2 : ℕ) := by
            positivity
          linarith
    -- Once the initial distance vanishes, every later iterate must stay at the optimizer.
    rw [hzero_all k, hinit_zero]
    simp
  · have hq_nonneg : 0 ≤ 1 - 1 / (α * κ(Lf, σ)) :=
      ProximalGradient.contractionFactor_nonneg_of_initial_distance_ne_zero
        (hproblem := hproblem) hstrong htraj hrule hL_bound hxStar hinit_zero
    induction k with
    | zero =>
        simp
    | succ n ih =>
        have hstep :
            ‖x (n + 1) - xStar‖ ^ (2 : ℕ) ≤
              (1 - 1 / (α * κ(Lf, σ))) * ‖x n - xStar‖ ^ (2 : ℕ) :=
          proximal_gradient_strongly_convex_step_distance_sq_le
            (hproblem := hproblem)
            hstrong
            htraj
            hrule
            hL_bound
            hxStar
            n
        have hmul :
            (1 - 1 / (α * κ(Lf, σ))) * ‖x n - xStar‖ ^ (2 : ℕ) ≤
              (1 - 1 / (α * κ(Lf, σ))) * ((1 - 1 / (α * κ(Lf, σ))) ^ n * ‖x 0 - xStar‖ ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
        -- Iterate the one-step contraction by multiplying the induction hypothesis by the
        -- nonnegative common factor.
        exact le_trans hstep (by
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmul)

/-- For the constant or B2 proximal-gradient rule with curvatures at most `α * Lf` and a
strongly convex smooth summand on its effective domain, the successor objective gap is
bounded by `(α * Lf / 2) * (1 - 1 / (α * κ(Lf, σ))) ^ (k + 1)` times the initial squared
distance to a minimizer. -/
theorem proximal_gradient_strongly_convex_objective_gap_le
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun y ↦ (f y).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hL_bound : ∀ k, (L k : ℝ) ≤ α * (Lf : ℝ))
    (hxStar : xStar ∈ XStar)
    (k : ℕ) :
    (f + g) (x (k + 1)) - (FOpt : EReal) ≤
      ((((α * (Lf : ℝ)) / 2) *
          (1 - 1 / (α * κ(Lf, σ))) ^ (k + 1) *
          ‖x 0 - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  have hgap_real :
      ((f + g) (x (k + 1))).toReal - FOpt ≤
        (((L k : ℝ) - (σ : ℝ)) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) -
          ((L k : ℝ) / 2) * ‖x (k + 1) - xStar‖ ^ (2 : ℕ) := by
    simpa only [norm_sub_rev xStar (x k), norm_sub_rev xStar (x (k + 1))] using
      ProximalGradient.strongConvex_stepGap_real (hproblem := hproblem)
        hstrong htraj hrule hxStar k
  have hdrop :
      ((f + g) (x (k + 1))).toReal - FOpt ≤
        (((L k : ℝ) - (σ : ℝ)) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) := by
    have hcoeff_nonneg : 0 ≤ (L k : ℝ) / 2 := by
      exact div_nonneg (le_of_lt (L k).2) (by positivity)
    have hterm_nonneg : 0 ≤ ((L k : ℝ) / 2) * ‖x (k + 1) - xStar‖ ^ (2 : ℕ) := by
      exact mul_nonneg hcoeff_nonneg (by positivity)
    -- Drop the nonpositive distance term from the real step-gap inequality.
    nlinarith
  have hα_pos : 0 < α :=
    hproblem.sublinearRateStepsizeRule_alpha_pos hrule
  have hLf_pos : 0 < (Lf : ℝ) :=
    hproblem.sublinearRateStepsizeRule_lf_pos hrule
  have hαLf_pos : 0 < α * (Lf : ℝ) := mul_pos hα_pos hLf_pos
  have hcoeff_le :
      (((L k : ℝ) - (σ : ℝ)) / 2) ≤ (((α * (Lf : ℝ)) - (σ : ℝ)) / 2) := by
    nlinarith [hL_bound k]
  have hdist_geom_public :
      ‖x k - xStar‖ ^ (2 : ℕ) ≤
        (1 - 1 / (α * κ(Lf, σ))) ^ k * ‖x 0 - xStar‖ ^ (2 : ℕ) :=
      proximal_gradient_strongly_convex_distance_sq_le_geometric
        (hproblem := hproblem)
        hstrong
        htraj
        hrule
        hL_bound
        hxStar
        k
  have hbase_explicit :
      1 - (σ : ℝ) / (Lf : ℝ) * α⁻¹ = 1 - (σ : ℝ) / (α * (Lf : ℝ)) := by
    field_simp [hα_pos.ne', hLf_pos.ne']
  have hdist_geom :
      ‖x k - xStar‖ ^ (2 : ℕ) ≤
        (1 - (σ : ℝ) / (α * (Lf : ℝ))) ^ k * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    rw [ProximalGradient.contractionFactor_eq_one_sub_ratio
      (hproblem := hproblem) htraj hrule] at hdist_geom_public
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hbase_explicit] using
      hdist_geom_public
  by_cases hinit_zero : ‖x 0 - xStar‖ ^ (2 : ℕ) = 0
  · have hzero_all : ∀ n, ‖x n - xStar‖ ^ (2 : ℕ) = 0 := by
      intro n
      induction n with
      | zero =>
          exact hinit_zero
      | succ n ih =>
          have hstep :
              ‖x (n + 1) - xStar‖ ^ (2 : ℕ) ≤
                (1 - 1 / (α * κ(Lf, σ))) * ‖x n - xStar‖ ^ (2 : ℕ) :=
            proximal_gradient_strongly_convex_step_distance_sq_le
              (hproblem := hproblem)
              hstrong
              htraj
              hrule
              hL_bound
              hxStar
              n
          rw [ih] at hstep
          have hdist_nonneg : 0 ≤ ‖x (n + 1) - xStar‖ ^ (2 : ℕ) := by
            positivity
          linarith
    have hgap_nonneg :
        0 ≤ ((f + g) (x (k + 1))).toReal - FOpt :=
      IsCompositeSmoothMinimizationProblem.nextGap_nonneg hproblem htraj k
    have hvalue :
        ((f + g) (x (k + 1))).toReal - FOpt = 0 := by
      rw [hzero_all k] at hdrop
      linarith
    -- In the zero-distance branch, the positive-iterate gap collapses to zero as well.
    rw [← IsCompositeSmoothMinimizationProblem.nextGap_eq_coe_sub_toReal hproblem htraj k]
    rw [hvalue, hinit_zero]
    simp
  · have hq_nonneg : 0 ≤ 1 - (σ : ℝ) / (α * (Lf : ℝ)) := by
      rw [← ProximalGradient.contractionFactor_eq_one_sub_ratio (hproblem := hproblem) htraj hrule]
      exact ProximalGradient.contractionFactor_nonneg_of_initial_distance_ne_zero
        (hproblem := hproblem) hstrong htraj hrule hL_bound hxStar hinit_zero
    have hcoeff_eq :
        (((α * (Lf : ℝ)) - (σ : ℝ)) / 2) =
          ((α * (Lf : ℝ)) / 2) * (1 - (σ : ℝ) / (α * (Lf : ℝ))) := by
      field_simp [hαLf_pos.ne']
    have hcoeff_nonneg : 0 ≤ (((α * (Lf : ℝ)) - (σ : ℝ)) / 2) := by
      rw [hcoeff_eq]
      exact mul_nonneg (by positivity) hq_nonneg
    have hbound1 :
        ((f + g) (x (k + 1))).toReal - FOpt ≤
          (((α * (Lf : ℝ)) - (σ : ℝ)) / 2) * ‖x k - xStar‖ ^ (2 : ℕ) := by
      exact le_trans hdrop (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
    have hbound2 :
        ((f + g) (x (k + 1))).toReal - FOpt ≤
          (((α * (Lf : ℝ)) - (σ : ℝ)) / 2) *
            ((1 - (σ : ℝ) / (α * (Lf : ℝ))) ^ k * ‖x 0 - xStar‖ ^ (2 : ℕ)) := by
      exact le_trans hbound1 (mul_le_mul_of_nonneg_left hdist_geom hcoeff_nonneg)
    rw [← IsCompositeSmoothMinimizationProblem.nextGap_eq_coe_sub_toReal hproblem htraj k]
    exact EReal.coe_le_coe_iff.mpr <| by
      calc
        ((f + g) (x (k + 1))).toReal - FOpt ≤
            (((α * (Lf : ℝ)) - (σ : ℝ)) / 2) *
              ((1 - (σ : ℝ) / (α * (Lf : ℝ))) ^ k * ‖x 0 - xStar‖ ^ (2 : ℕ)) := hbound2
        _ = ((α * (Lf : ℝ)) / 2) *
              (1 - (σ : ℝ) / (α * (Lf : ℝ))) *
              ((1 - (σ : ℝ) / (α * (Lf : ℝ))) ^ k * ‖x 0 - xStar‖ ^ (2 : ℕ)) := by
              rw [hcoeff_eq]
        _ = ((α * (Lf : ℝ)) / 2) *
              (1 - (σ : ℝ) / (α * (Lf : ℝ))) ^ (k + 1) *
              ‖x 0 - xStar‖ ^ (2 : ℕ) := by
              simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]
        _ = ((α * (Lf : ℝ)) / 2) *
              (1 - 1 / (α * κ(Lf, σ))) ^ (k + 1) *
              ‖x 0 - xStar‖ ^ (2 : ℕ) := by
              rw [ProximalGradient.contractionFactor_eq_one_sub_ratio
                (hproblem := hproblem) htraj hrule]

/-- For a proximal-gradient trajectory using the sublinear-rate stepsize rule with
curvatures at most `α * Lf` and a strongly convex smooth summand on its effective
domain, the objective gap at a positive index `k` is bounded by
`(α * Lf / 2) * (1 - 1 / (α * κ(Lf, σ))) ^ k` times the initial squared distance to a
minimizer. -/
lemma ProximalGradient.strongConvex_gap_le_at_pnat
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun y ↦ (f y).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hL_bound : ∀ n, (L n : ℝ) ≤ α * (Lf : ℝ))
    (hxStar : xStar ∈ XStar)
    (k : ℕ+) :
    (f + g) (x k) - (FOpt : EReal) ≤
      ((((α * (Lf : ℝ)) / 2) *
          (1 - 1 / (α * κ(Lf, σ))) ^ (k : ℕ) *
          ‖x 0 - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  -- Apply the successor estimate at the predecessor of the positive index.
  have hgap :=
    proximal_gradient_strongly_convex_objective_gap_le
      (hproblem := hproblem)
      hstrong
      htraj
      hrule
      hL_bound
      hxStar
      k.natPred
  simpa [PNat.natPred_add_one] using hgap

/-- For a proximal-gradient trajectory with modulus of strong convexity `σ` for the
smooth summand on its effective domain and the sublinear-rate stepsize rule with
curvatures at most `α * Lf`, let `R` bound the initial distance to a minimizer.
At a positive index `k` at least
`α * κ(Lf, σ) * log (1 / ε) + α * κ(Lf, σ) * log (α * Lf * R ^ 2 / 2)`,
the composite objective gap is at most the positive tolerance `ε`. -/
theorem ProximalGradient.strongConvex_gap_le_of_log_iteration_bound
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun y ↦ (f y).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hL_bound : ∀ n, (L n : ℝ) ≤ α * (Lf : ℝ))
    (hxStar : xStar ∈ XStar)
    (ε : PosReal) (R : ℝ) (hR : ‖x 0 - xStar‖ ≤ R)
    (k : ℕ+)
    (hiter :
      α * κ(Lf, σ) * Real.log (1 / (ε : ℝ)) +
          α * κ(Lf, σ) * Real.log (α * (Lf : ℝ) * R ^ (2 : ℕ) / 2) ≤
        (k : ℝ)) :
    (f + g) (x k) - (FOpt : EReal) ≤ ((ε : ℝ) : EReal) := by
  have hgap := ProximalGradient.strongConvex_gap_le_at_pnat
    (hproblem := hproblem) hstrong htraj hrule hL_bound hxStar k
  by_cases hinit_zero : ‖x 0 - xStar‖ ^ (2 : ℕ) = 0
  · have hgap_zero : (f + g) (x k) - (FOpt : EReal) ≤ ((0 : ℝ) : EReal) := by
      -- The geometric bound collapses to zero when the initial distance vanishes.
      simpa [hinit_zero] using hgap
    exact hgap_zero.trans (EReal.coe_le_coe_iff.mpr ε.2.le)
  · let t : ℝ := 1 / (α * κ(Lf, σ))
    let A : ℝ := α * (Lf : ℝ) * R ^ (2 : ℕ) / 2
    have hα_pos : 0 < α := hproblem.sublinearRateStepsizeRule_alpha_pos hrule
    have hLf_pos : 0 < (Lf : ℝ) := hproblem.sublinearRateStepsizeRule_lf_pos hrule
    have hκ_pos : 0 < κ(Lf, σ) := by
      rw [condition_number_eq]
      exact div_pos hLf_pos σ.2
    have ht_pos : 0 < t := one_div_pos.mpr (mul_pos hα_pos hκ_pos)
    have hq_nonneg : 0 ≤ 1 - t :=
      ProximalGradient.contractionFactor_nonneg_of_initial_distance_ne_zero
        (hproblem := hproblem) hstrong htraj hrule hL_bound hxStar hinit_zero
    have ht_le : t ≤ 1 := sub_nonneg.mp hq_nonneg
    have hR_sq_le : ‖x 0 - xStar‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by
      rw [pow_two, pow_two]
      nlinarith [norm_nonneg (x 0 - xStar), hR]
    have hinit_pos : 0 < ‖x 0 - xStar‖ ^ (2 : ℕ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hinit_zero)
    have hA_pos : 0 < A :=
      div_pos (mul_pos (mul_pos hα_pos hLf_pos) (hinit_pos.trans_le hR_sq_le)) (by positivity)
    have hthreshold : Real.log (A / (ε : ℝ)) / t ≤ ((k : ℕ) : ℝ) := by
      -- Combine the two logarithms and undo division by the reciprocal rate.
      have hlog_eq :
          Real.log (A / (ε : ℝ)) / t =
            α * κ(Lf, σ) * Real.log (1 / (ε : ℝ)) + α * κ(Lf, σ) * Real.log A := by
        simp only [t, Real.log_div hA_pos.ne' ε.2.ne', one_div, div_inv_eq_mul, Real.log_inv]
        ring
      rw [hlog_eq]
      exact hiter
    have hcoeff_nonneg : 0 ≤ ((α * (Lf : ℝ)) / 2) * (1 - t) ^ (k : ℕ) :=
      mul_nonneg (by positivity) (pow_nonneg hq_nonneg _)
    apply hgap.trans
    apply EReal.coe_le_coe_iff.mpr
    calc
      ((α * (Lf : ℝ)) / 2) * (1 - t) ^ (k : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) ≤
          ((α * (Lf : ℝ)) / 2) * (1 - t) ^ (k : ℕ) * R ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left hR_sq_le hcoeff_nonneg
      _ = A * (1 - t) ^ (k : ℕ) := by
        dsimp [A]
        ring
      _ ≤ A * Real.exp (-(t * ((k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_exp_neg_mul ht_le (k : ℕ)) hA_pos.le
      _ ≤ (ε : ℝ) := Real.mul_exp_neg_mul_le_of_log_div_le hA_pos ε.2 ht_pos hthreshold

end
