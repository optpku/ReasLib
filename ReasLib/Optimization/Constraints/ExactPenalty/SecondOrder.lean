/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.MixedConstraintOptimality
public import ReasLib.Optimization.Constraints.ExactPenalty
public import ReasLib.Topology.Order.StrictLocalMin
import ReasLib.Optimization.Problems.IndexedConstraintProblem.SecondOrder
import ReasLib.Analysis.Calculus.TangentCone.LocalMin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Second-order sufficiency for exact penalties

For a problem with equality and inequality constraints, the second-order sufficient
condition at a multiplier point yields strict local minimality of the nonsmooth exact
penalty over the ambient Euclidean space. The result assumes that the penalty kernel
dominates δ times the ℓ₁ norm of the violation vector for some δ > 0, and that the
penalty weight times δ exceeds the ℓ∞ norm of the multiplier.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace ReasLib.Optimization.Constraints.MixedConstraintProblem

variable {n m : ℕ}

/-- If the penalty at a comparison point is at most its value at a multiplier point,
the Lagrangian gap plus `(σδ − ‖λ‖∞)` times the ℓ₁ violation is nonpositive.
The nonnegative penalty parameter scales the kernel’s global ℓ₁ lower bound. -/
private lemma lagrangianGap_le_of_penalty_le
    (problem : MixedConstraintProblem n m) (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
    (σ δ : ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) [IsStrongDistanceFunction h]
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (hσ_nonneg : 0 ≤ σ)
    (h_lower_l1 : ∀ c : EuclideanSpace ℝ (Fin m), δ * EuclideanSpace.l1Norm c ≤ h c)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : problem.nonsmoothExactPenalty h σ x ≤ problem.nonsmoothExactPenalty h σ xStar) :
    problem.lagrangian x lamStar - problem.lagrangian xStar lamStar +
      (σ * δ - EuclideanSpace.lInfNorm lamStar) * EuclideanSpace.l1Norm (problem.constraintViolation x) ≤ 0 := by
  have hxStar_feasible : xStar ∈ problem.feasibleSet := h_multiplier.feasible
  have hPenaltyStar :
      problem.nonsmoothExactPenalty h σ xStar = problem.objective xStar :=
    problem.exactPenalty_eq_objective_of_mem h σ hxStar_feasible
  have hPenaltyGap :
      problem.objective x + σ * h (problem.constraintViolation x) ≤ problem.objective xStar := by
    rw [problem.nonsmoothExactPenalty_apply, hPenaltyStar] at hx
    exact hx
  have hScaledLower :
      σ * δ * EuclideanSpace.l1Norm (problem.constraintViolation x) ≤ σ * h (problem.constraintViolation x) := by
    -- Scale the global `ℓ₁` lower bound by the nonnegative penalty parameter.
    have hbase := h_lower_l1 (problem.constraintViolation x)
    have hmul :
        σ * (δ * EuclideanSpace.l1Norm (problem.constraintViolation x)) ≤ σ * h (problem.constraintViolation x) :=
      mul_le_mul_of_nonneg_left hbase hσ_nonneg
    simpa [mul_assoc] using hmul
  have hPenaltyCore :
      problem.objective x - problem.objective xStar +
        σ * δ * EuclideanSpace.l1Norm (problem.constraintViolation x) ≤ 0 := by
    nlinarith
  have hMultiplierCore :
      -EuclideanSpace.lInfNorm lamStar * EuclideanSpace.l1Norm (problem.constraintViolation x) ≤ ∑ i : Fin m, lamStar i * problem.constraint i x :=
    problem.neg_lInfNorm_mul_violation_le_sum x lamStar h_multiplier.dualFeasible
  have hCombined :
      problem.objective x - ∑ i : Fin m, lamStar i * problem.constraint i x -
          problem.objective xStar +
          (σ * δ - EuclideanSpace.lInfNorm lamStar) * EuclideanSpace.l1Norm (problem.constraintViolation x) ≤ 0 := by
    nlinarith
  -- Rewrite the Lagrangian values and collapse the base-point correction term.
  rw [problem.lagrangian_eq,
    h_multiplier.lagrangian_eq_objective]
  exact hCombined

/-- Along a sequence converging to and avoiding `xStar`, if the normalized displacements
converge to `d`, then the first-order quotient of a scalar field differentiable at `xStar`
converges to its derivative at `xStar` applied to `d`. -/
private lemma tendsto_div_norm_sub_of_differentiableAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {xStar d : EuclideanSpace ℝ (Fin n)}
    (h_diff : DifferentiableAt ℝ f xStar)
    (_hxSeq_ne : ∀ k, xSeq k ≠ xStar)
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar))
    (hd_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)) atTop (nhds d)) :
    Tendsto (fun k ↦ (f (xSeq k) - f xStar) / ‖xSeq k - xStar‖)
      atTop (nhds (fderiv ℝ f xStar d)) := by
  let f' := fderiv ℝ f xStar
  have hfd : HasFDerivAt f f' xStar := h_diff.hasFDerivAt
  have hrem :
      Tendsto
        (fun k ↦ ‖xSeq k - xStar‖⁻¹ * ‖f (xSeq k) - f xStar - f' (xSeq k - xStar)‖)
        atTop (nhds 0) := by
    -- The Fréchet remainder is `o (‖x - xStar‖)` along the convergent sequence.
    exact (hasFDerivAt_iff_tendsto.mp hfd).comp hxSeq_tendsto
  have hlin :
      Tendsto (fun k ↦ f' (‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar))) atTop (nhds (f' d)) := by
    -- The derivative term follows from continuity of the fixed linear map `f'`.
    exact f'.continuous.tendsto d |>.comp hd_tendsto
  have hdiffquot :
      Tendsto
        (fun k ↦
          (f (xSeq k) - f xStar) / ‖xSeq k - xStar‖ -
            f' (‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)))
        atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine Tendsto.congr' ?_ hrem
    filter_upwards with k
    have hEq :
        (f (xSeq k) - f xStar) / ‖xSeq k - xStar‖ -
            f' (‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)) =
          ‖xSeq k - xStar‖⁻¹ * (f (xSeq k) - f xStar - f' (xSeq k - xStar)) := by
      -- Isolate the scalar quotient algebra before taking norms.
      rw [div_eq_inv_mul, map_smul]
      ring
    rw [show
      ‖(f (xSeq k) - f xStar) / ‖xSeq k - xStar‖ -
          f' (‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)) -
          0‖ =
        ‖(f (xSeq k) - f xStar) / ‖xSeq k - xStar‖ -
            f' (‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar))‖ by
      simp]
    rw [hEq, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  have hsum := hdiffquot.add hlin
  -- Add the vanishing remainder to the derivative limit to recover the original quotient.
  convert hsum using 1
  · ext k
    abel_nf
  · simp [f']

/-- If the penalty comparison already yields
`L(x_k, λ*) - L(x*, λ*) + a ‖c⁽-⁾(x_k)‖₁ ≤ 0` with `a > 0`, then the violation ratio
`‖c⁽-⁾(x_k)‖₁ / ‖x_k - x*‖` tends to `0`. -/
private lemma tendsto_violationRatio_of_penalty_upper
    (problem : MixedConstraintProblem n m) (xStar d : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
    (a : ℝ) (ha : 0 < a)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxSeq_ne : ∀ k, xSeq k ≠ xStar)
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar))
    (hd_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)) atTop (nhds d))
    (h_upper :
      ∀ k,
        problem.lagrangian (xSeq k) lamStar - problem.lagrangian xStar lamStar +
          a * EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) ≤ 0) :
    Tendsto (fun k ↦ EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) / ‖xSeq k - xStar‖) atTop (nhds 0) := by
  let gap : ℕ → ℝ := fun k ↦
    (problem.lagrangian (xSeq k) lamStar - problem.lagrangian xStar lamStar) /
      ‖xSeq k - xStar‖
  let ratio : ℕ → ℝ := fun k ↦ EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) / ‖xSeq k - xStar‖
  have hgap_tendsto : Tendsto gap atTop (nhds 0) := by
    have hquot :=
      tendsto_div_norm_sub_of_differentiableAt
        h_multiplier.lagrangianDifferentiableAt hxSeq_ne hxSeq_tendsto hd_tendsto
    have hderiv_zero :
        fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian x lamStar) xStar d = 0 := by
      -- Stationarity kills the first-order Lagrangian term in the difference quotient.
      simpa [h_multiplier.stationarity] using
        (inner_gradient_left (𝕜 := ℝ)
          (f := fun x : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian x lamStar) (x := xStar) (y := d)).symm
    simpa [gap, hderiv_zero] using hquot
  have hscaled_tendsto : Tendsto (fun k ↦ a * ratio k) atTop (nhds 0) := by
    have habs_gap_tendsto : Tendsto (fun k ↦ |gap k|) atTop (nhds 0) := by
      have hcomp :
          Tendsto (abs ∘ gap) atTop (nhds (abs 0)) :=
        continuous_abs.continuousAt.tendsto.comp hgap_tendsto
      convert hcomp using 1
      · ext k
        rfl
      · simp
    refine squeeze_zero_norm ?_ habs_gap_tendsto
    intro k
    have hden_pos : 0 < ‖xSeq k - xStar‖ := by
      refine norm_pos_iff.2 ?_
      exact sub_ne_zero.2 (hxSeq_ne k)
    have hratio_nonneg : 0 ≤ ratio k := by
      exact div_nonneg (norm_nonneg _) hden_pos.le
    have hscaled_nonneg : 0 ≤ a * ratio k := mul_nonneg ha.le hratio_nonneg
    have hraw := mul_le_mul_of_nonneg_right (h_upper k) (inv_nonneg.2 hden_pos.le)
    have hdiv : gap k + a * ratio k ≤ 0 := by
      -- Divide the penalty inequality by the positive step length.
      simpa only [gap, ratio, div_eq_mul_inv, add_mul, mul_assoc, zero_mul] using hraw
    have hgap_nonpos : gap k ≤ 0 := by
      linarith
    have habs_left : ‖a * ratio k‖ ≤ |gap k| := by
      rw [Real.norm_eq_abs, abs_of_nonneg hscaled_nonneg, abs_of_nonpos hgap_nonpos]
      linarith
    simpa [Real.norm_eq_abs] using habs_left
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hconst_mul :
      Tendsto (fun k ↦ a⁻¹ * (a * ratio k)) atTop (nhds (a⁻¹ * 0)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ a⁻¹) atTop (nhds a⁻¹)).mul hscaled_tendsto
  -- Cancel the fixed positive coefficient `a` to recover the raw violation ratio.
  simpa [ratio, div_eq_mul_inv, ha_ne, mul_assoc, mul_left_comm, mul_comm] using hconst_mul

/-- If the normalized `ℓ₁` violation tends to `0`, then
each fixed violation coordinate divided by the step length also tends to `0`. -/
private lemma tendsto_violationCoordRatio_of_l1
    (problem : MixedConstraintProblem n m) (xStar : EuclideanSpace ℝ (Fin n)) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (i : Fin m)
    (hxSeq_ne : ∀ k, xSeq k ≠ xStar)
    (h_ratio :
      Tendsto (fun k ↦ EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) / ‖xSeq k - xStar‖) atTop (nhds 0)) :
    Tendsto (fun k ↦ ((problem.constraintViolation (xSeq k)) i) / ‖xSeq k - xStar‖) atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm ?_ h_ratio
  intro k
  have hden_pos : 0 < ‖xSeq k - xStar‖ := by
    refine norm_pos_iff.2 ?_
    exact sub_ne_zero.2 (hxSeq_ne k)
  have hcoord_le :
      |(problem.constraintViolation (xSeq k)) i| ≤ EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) := by
    -- Route correction: replace the stalled norm bookkeeping by the direct coordinate-vs-`ℓ₁`
    -- estimate on the finite sum formula for `‖·‖₁`.
    rw [EuclideanSpace.l1Norm_eq_sum_abs]
    simpa using
      (Finset.single_le_sum
        (fun j _ ↦ abs_nonneg ((problem.constraintViolation (xSeq k)) j))
        (Finset.mem_univ i) :
        |(problem.constraintViolation (xSeq k)) i| ≤ ∑ j : Fin m, |(problem.constraintViolation (xSeq k)) j|)
  have hscaled :
      |(problem.constraintViolation (xSeq k)) i| * ‖xSeq k - xStar‖⁻¹ ≤
        EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) * ‖xSeq k - xStar‖⁻¹ :=
    mul_le_mul_of_nonneg_right hcoord_le (inv_nonneg.2 hden_pos.le)
  -- Divide the coordinate bound by the positive step length.
  simp only [Real.norm_eq_abs, abs_abs, sub_zero, abs_div, abs_of_nonneg hden_pos.le]
  simpa only [div_eq_mul_inv] using hscaled

/-- On an equality coordinate, a vanishing normalized
violation forces the linearized constraint pairing to vanish. -/
private lemma pairing_eq_zero_of_eq_violationRatio
    (problem : MixedConstraintProblem n m) (xStar d : EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (hi : i.1 < problem.eqCount)
    (hxStar : xStar ∈ problem.feasibleSet)
    (h_constraints : ∀ j, DifferentiableAt ℝ (problem.constraint j) xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxSeq_ne : ∀ k, xSeq k ≠ xStar)
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar))
    (hd_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)) atTop (nhds d))
    (h_coord :
      Tendsto (fun k ↦ ((problem.constraintViolation (xSeq k)) i) / ‖xSeq k - xStar‖) atTop (nhds 0)) :
    problem.linearizedConstraintPairing xStar d i = 0 := by
  have hx_eq : problem.constraint i xStar = 0 :=
    (problem.mem_feasibleSet_iff xStar).1 hxStar |>.1 i hi
  have h_coord_constraint :
      Tendsto
        (fun k ↦ (problem.constraint i (xSeq k) - problem.constraint i xStar) /
          ‖xSeq k - xStar‖)
        atTop (nhds 0) := by
    -- On the equality block, the violation coordinate is the raw constraint value itself.
    have h_coord_eq :
        (fun k ↦ (problem.constraint i (xSeq k) - problem.constraint i xStar) /
          ‖xSeq k - xStar‖) =
          (fun k ↦ ((problem.constraintViolation (xSeq k)) i) / ‖xSeq k - xStar‖) := by
      funext k
      simp [problem.constraintViolation_eq, PiLp.toLp_apply, hi, hx_eq]
    simpa [h_coord_eq] using h_coord
  have h_quot :
      Tendsto
        (fun k ↦ (problem.constraint i (xSeq k) - problem.constraint i xStar) /
          ‖xSeq k - xStar‖)
        atTop (nhds (problem.linearizedConstraintPairing xStar d i)) := by
    -- The differentiability quotient limit identifies the equality pairing with that limit.
    rw [linearizedConstraintPairing_eq_fderiv]
    exact
      tendsto_div_norm_sub_of_differentiableAt
        (f := problem.constraint i) (xSeq := xSeq) (xStar := xStar) (d := d)
        (h_constraints i) hxSeq_ne hxSeq_tendsto hd_tendsto
  have h_unique : 0 = problem.linearizedConstraintPairing xStar d i :=
    tendsto_nhds_unique h_coord_constraint h_quot
  simpa using h_unique.symm

/-- On an active inequality coordinate, a vanishing
normalized violation forces the linearized constraint pairing to be nonnegative. -/
private lemma pairing_nonneg_of_active_violationRatio
    (problem : MixedConstraintProblem n m) (xStar d : EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (hi : problem.eqCount ≤ i.1)
    (hactive : problem.constraint i xStar = 0)
    (h_constraints : ∀ j, DifferentiableAt ℝ (problem.constraint j) xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxSeq_ne : ∀ k, xSeq k ≠ xStar)
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar))
    (hd_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)) atTop (nhds d))
    (h_coord :
      Tendsto (fun k ↦ ((problem.constraintViolation (xSeq k)) i) / ‖xSeq k - xStar‖) atTop (nhds 0)) :
    0 ≤ problem.linearizedConstraintPairing xStar d i := by
  have hi_not_lt : ¬ i.1 < problem.eqCount := Nat.not_lt_of_ge hi
  have h_quot :
      Tendsto
        (fun k ↦ (problem.constraint i (xSeq k) - problem.constraint i xStar) /
          ‖xSeq k - xStar‖)
        atTop (nhds (problem.linearizedConstraintPairing xStar d i)) := by
    -- The raw constraint quotient converges to the linearized pairing on the active branch too.
    rw [linearizedConstraintPairing_eq_fderiv]
    exact
      tendsto_div_norm_sub_of_differentiableAt
        (f := problem.constraint i) (xSeq := xSeq) (xStar := xStar) (d := d)
        (h_constraints i) hxSeq_ne hxSeq_tendsto hd_tendsto
  have h_min :
      Tendsto
        (fun k ↦ min
          ((problem.constraint i (xSeq k) - problem.constraint i xStar) /
            ‖xSeq k - xStar‖) 0)
        atTop (nhds (min (problem.linearizedConstraintPairing xStar d i) 0)) := by
    -- Apply continuity of `t ↦ min t 0` to the differentiability quotient limit.
    exact ((continuous_id.min continuous_const).continuousAt.tendsto).comp h_quot
  have h_coord_min :
      Tendsto
        (fun k ↦ min
          ((problem.constraint i (xSeq k) - problem.constraint i xStar) /
            ‖xSeq k - xStar‖) 0)
        atTop (nhds 0) := by
    -- The inequality violation is exactly the clipped quotient because the step lengths are
    -- positive and the active value at `xStar` is `0`.
    have h_coord_eq :
        (fun k ↦ min
          ((problem.constraint i (xSeq k) - problem.constraint i xStar) /
            ‖xSeq k - xStar‖) 0) =
          (fun k ↦ ((problem.constraintViolation (xSeq k)) i) / ‖xSeq k - xStar‖) := by
      funext k
      have hden_pos : 0 < ‖xSeq k - xStar‖ := by
        refine norm_pos_iff.2 ?_
        exact sub_ne_zero.2 (hxSeq_ne k)
      calc
        min
            ((problem.constraint i (xSeq k) - problem.constraint i xStar) /
              ‖xSeq k - xStar‖) 0
            = min (problem.constraint i (xSeq k) / ‖xSeq k - xStar‖)
                (0 / ‖xSeq k - xStar‖) := by
                  simp [hactive]
        _ = min (problem.constraint i (xSeq k)) 0 / ‖xSeq k - xStar‖ := by
              simpa using
                (min_div_div_right hden_pos.le (problem.constraint i (xSeq k)) 0)
        _ = ((problem.constraintViolation (xSeq k)) i) / ‖xSeq k - xStar‖ := by
              simp [problem.constraintViolation_eq, PiLp.toLp_apply, hi_not_lt]
    simpa [h_coord_eq] using h_coord
  have h_min_eq_zero : min (problem.linearizedConstraintPairing xStar d i) 0 = 0 :=
    tendsto_nhds_unique h_min h_coord_min
  -- Reading off `min a 0 = 0` gives the required nonnegativity of the active pairing.
  by_cases hpair_nonpos : problem.linearizedConstraintPairing xStar d i ≤ 0
  · have hpair_zero : problem.linearizedConstraintPairing xStar d i = 0 := by
      rw [min_eq_left hpair_nonpos] at h_min_eq_zero
      exact h_min_eq_zero
    linarith
  · exact le_of_lt (lt_of_not_ge hpair_nonpos)

/-- If the normalized violation ratio tends to `0` along a
normalized bad sequence, then the limiting direction lies in `LFD(xStar, X)`. -/
private lemma mem_linearized_of_violationRatio
    (problem : MixedConstraintProblem n m) (xStar d : EuclideanSpace ℝ (Fin n))
    (hxStar : xStar ∈ problem.feasibleSet)
    (h_activeGrad :
      problem.toIndexedProblem.HasDifferentiableActiveConstraintsAt xStar.ofLp)
    (h_constraints : ∀ i, DifferentiableAt ℝ (problem.constraint i) xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxSeq_ne : ∀ k, xSeq k ≠ xStar)
    (hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar))
    (hd_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖⁻¹ • (xSeq k - xStar)) atTop (nhds d))
    (h_ratio :
      Tendsto (fun k ↦ EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) / ‖xSeq k - xStar‖) atTop (nhds 0)) :
    d ∈ problem.linearizedFeasibleDirectionSet xStar := by
  refine (problem.mem_linearizedFeasibleDirectionSet_iff xStar d).2 ?_
  refine ⟨hxStar, h_activeGrad, ?_, ?_⟩
  · intro i hi
    -- Equality coordinates inherit the zero directional pairing from the coordinatewise limit.
    exact
      pairing_eq_zero_of_eq_violationRatio
        problem xStar d i hi hxStar h_constraints hxSeq_ne hxSeq_tendsto hd_tendsto
        (tendsto_violationCoordRatio_of_l1
          problem xStar i hxSeq_ne h_ratio)
  · intro i hi hactive
    -- Active inequality coordinates inherit nonnegative directional pairings from the clipped
    -- coordinate limit.
    exact
      pairing_nonneg_of_active_violationRatio
        problem xStar d i hi hactive h_constraints hxSeq_ne hxSeq_tendsto hd_tendsto
        (tendsto_violationCoordRatio_of_l1
          problem xStar i hxSeq_ne h_ratio)

/-- If the second-order sufficient condition holds at `xStar` with multiplier `lamStar`,
then `xStar` strictly locally minimizes the nonsmooth exact penalty on the whole Euclidean
space whenever the strong distance kernel has global lower bound `δ` times the ℓ₁ norm
with `δ > 0` and `σ * δ` exceeds the ℓ∞ norm of `lamStar`. -/
theorem isStrictLocalMin_exactPenalty_of_sosc
    (problem : MixedConstraintProblem n m) (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
    (σ δ : ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) [IsStrongDistanceFunction h]
    (h_sosc : problem.SecondOrderSufficientCondition xStar lamStar)
    (hδ : 0 < δ)
    (h_lower_l1 : ∀ c : EuclideanSpace ℝ (Fin m), δ * EuclideanSpace.l1Norm c ≤ h c)
    (h_sigma : σ * δ > EuclideanSpace.lInfNorm lamStar) :
    IsStrictLocalMin (problem.nonsmoothExactPenalty h σ) xStar := by
  have h_multiplier : problem.IsLagrangeMultiplier xStar lamStar :=
    h_sosc.isLagrangeMultiplier
  have hσ_pos : 0 < σ := by
    have hlinfty_nonneg : 0 ≤ EuclideanSpace.lInfNorm lamStar := by
      rw [linftyNorm_eq_coordNorm]
      exact norm_nonneg _
    nlinarith
  have hσ_nonneg : 0 ≤ σ := hσ_pos.le
  by_contra h_not
  have h_not_on : ¬ IsStrictLocalMinOn (problem.nonsmoothExactPenalty h σ) Set.univ xStar := by
    intro h_on
    apply h_not
    rw [ReasLib.isStrictLocalMin_iff_eventually_lt]
    simpa only [← Set.compl_eq_univ_sdiff] using h_on.2
  obtain ⟨xSeq, hxSeq⟩ :=
    existsCounterexampleSequence_of_not_isStrictLocalMinOn (Set.mem_univ xStar) h_not_on
  have hxSeq_ne : ∀ k, xSeq k ≠ xStar := fun k ↦ (hxSeq k).2.1
  have hxSeq_bound :
      ∀ k, ‖xSeq k - xStar‖ ≤ 1 / ((k : ℝ) + 1) := fun k ↦ (hxSeq k).2.2.1
  have hxSeq_penalty :
      ∀ k,
        problem.lagrangian (xSeq k) lamStar - problem.lagrangian xStar lamStar +
            (σ * δ - EuclideanSpace.lInfNorm lamStar) * EuclideanSpace.l1Norm (problem.constraintViolation (xSeq k)) ≤ 0 := by
    intro k
    -- Every counterexample point satisfies the penalty-vs-Lagrangian inequality.
    exact lagrangianGap_le_of_penalty_le
      problem xStar lamStar σ δ h h_multiplier hσ_nonneg h_lower_l1 (hxSeq k).2.2.2
  have hxSeq_norm_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖) atTop (nhds (0 : ℝ)) := by
    -- The explicit radius bound forces the counterexample points back to `xStar`.
    refine squeeze_zero (fun k ↦ norm_nonneg _) hxSeq_bound tendsto_one_div_add_atTop_nhds_zero_nat
  have hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hxSeq_norm_tendsto
  rcases existsTendstoNormalizedDisplacementSubseq hxSeq_ne with
    ⟨d, hd_sphere, φ, hφ, hd_tendsto⟩
  have hsubseq_tendsto : Tendsto (xSeq ∘ φ) atTop (nhds xStar) :=
    hxSeq_tendsto.comp hφ.tendsto_atTop
  have ha : 0 < σ * δ - EuclideanSpace.lInfNorm lamStar := by
    linarith
  have h_ratio_subseq :
      Tendsto
        (fun k ↦ EuclideanSpace.l1Norm (problem.constraintViolation (xSeq (φ k))) / ‖xSeq (φ k) - xStar‖)
        atTop (nhds 0) := by
    -- The bad penalty comparison drives the normalized violation ratio to `0` on the chosen
    -- subsequence.
    exact
      tendsto_violationRatio_of_penalty_upper
        problem xStar d lamStar (σ * δ - EuclideanSpace.lInfNorm lamStar) ha h_multiplier
        (fun k ↦ hxSeq_ne (φ k)) hsubseq_tendsto hd_tendsto (fun k ↦ hxSeq_penalty (φ k))
  have h_bridge_data :
      ContDiffAt ℝ 2 problem.toIndexedProblem.objective xStar.ofLp ∧
        ∀ i,
          ContDiffAt ℝ 2 (problem.toIndexedProblem.constraint i) xStar.ofLp := by
    -- Transport the `C²` data to the indexed constrained-problem owner once.
    exact
      contDiffAt_coordinateData
        problem xStar h_sosc.objective_contDiffAt h_sosc.constraint_contDiffAt
  have h_bridge_constraints :
      problem.toIndexedProblem.HasDifferentiableConstraintsAt xStar.ofLp := by
    intro i
    exact (h_bridge_data.2 i).differentiableAt (by norm_num)
  have h_source_constraints : ∀ i, DifferentiableAt ℝ (problem.constraint i) xStar := by
    intro i
    exact (h_sosc.constraint_contDiffAt i).differentiableAt (by norm_num)
  have hd_linearized :
      d ∈ problem.linearizedFeasibleDirectionSet xStar := by
    exact
      mem_linearized_of_violationRatio
        problem xStar d h_multiplier.feasible
        h_bridge_constraints.hasDifferentiableActiveConstraintsAt h_source_constraints
        (fun k ↦ hxSeq_ne (φ k)) hsubseq_tendsto hd_tendsto h_ratio_subseq
  have hd_nonzero : d ≠ 0 := by
    -- A limit point on the unit sphere cannot vanish.
    have hd_norm : ‖d‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hd_sphere
    intro hd_zero
    simp [hd_zero] at hd_norm
  let delta : ℕ → ℝ := fun k ↦ ‖xSeq (φ k) - xStar‖
  let dSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (delta k)⁻¹ • (xSeq (φ k) - xStar)
  let dSeqBridge : ℕ → Fin n → ℝ := fun k ↦ (dSeq k).ofLp
  have h_delta_pos : ∀ k, 0 < delta k := by
    intro k
    dsimp [delta]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hxSeq_ne (φ k)))
  have hdSeq_tendsto : Tendsto dSeq atTop (nhds d) := by
    simpa [dSeq, delta] using hd_tendsto
  have hdSeqBridge_tendsto :
      Tendsto dSeqBridge atTop (nhds d.ofLp) := by
    -- The point-space trace directions are just the Euclidean ones viewed through `ofLp`.
    change Tendsto (WithLp.ofLp ∘ dSeq) atTop (nhds d.ofLp)
    exact ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).tendsto d).comp hdSeq_tendsto
  have hdelta_tendsto : Tendsto delta atTop (nhds (0 : ℝ)) := by
    change Tendsto ((fun k ↦ ‖xSeq k - xStar‖) ∘ φ) atTop (nhds (0 : ℝ))
    exact hxSeq_norm_tendsto.comp hφ.tendsto_atTop
  have htrace_eq : ∀ k, xStar + delta k • dSeq k = xSeq (φ k) := by
    intro k
    have hk_ne : delta k ≠ 0 := ne_of_gt (h_delta_pos k)
    dsimp [delta, dSeq]
    rw [smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
    simp [sub_eq_add_neg]
  have h_upper :
      ∀ k,
        problem.toIndexedProblem.euclideanLagrangian lamStar.ofLp
            (WithLp.toLp 2 (xStar.ofLp + delta k • dSeqBridge k)) ≤
          problem.toIndexedProblem.euclideanLagrangian lamStar.ofLp
            (WithLp.toLp 2 xStar.ofLp) := by
    intro k
    have hgap :
        problem.lagrangian (xSeq (φ k)) lamStar ≤ problem.lagrangian xStar lamStar := by
      have hviolation_nonneg :
          0 ≤ (σ * δ - EuclideanSpace.lInfNorm lamStar) * EuclideanSpace.l1Norm (problem.constraintViolation (xSeq (φ k))) := by
        exact mul_nonneg ha.le (norm_nonneg _)
      linarith [hxSeq_penalty (φ k)]
    have hlagrangian_eq :
        ∀ x : EuclideanSpace ℝ (Fin n),
          problem.toIndexedProblem.euclideanLagrangian lamStar.ofLp x =
            problem.lagrangian x lamStar := by
      intro x
      rw [IndexedConstraintProblem.euclideanLagrangian_eq]
      rfl
    -- Rewrite the indexed trace point back to the sequence point.
    calc
      problem.toIndexedProblem.euclideanLagrangian lamStar.ofLp
          (WithLp.toLp 2 (xStar.ofLp + delta k • dSeqBridge k)) =
            problem.toIndexedProblem.euclideanLagrangian lamStar.ofLp
              (xStar + delta k • dSeq k) := by
                simp [dSeqBridge]
      _ = problem.lagrangian (xStar + delta k • dSeq k) lamStar := by
            exact hlagrangian_eq (xStar + delta k • dSeq k)
      _ = problem.lagrangian (xSeq (φ k)) lamStar := by rw [htrace_eq k]
      _ ≤ problem.lagrangian xStar lamStar := hgap
      _ = problem.toIndexedProblem.euclideanLagrangian lamStar.ofLp xStar := by
            symm
            exact hlagrangian_eq xStar
      _ = problem.toIndexedProblem.euclideanLagrangian lamStar.ofLp
            (WithLp.toLp 2 xStar.ofLp) := by
              simp
  have h_hessian_nonpos :
      problem.toIndexedProblem.lagrangianHessianQuadratic
        xStar.ofLp lamStar.ofLp d.ofLp ≤ 0 := by
    -- The indexed upper-trace Taylor estimate closes the contradiction once the direction is
    -- known to be linearized feasible.
    exact
      problem.toIndexedProblem.lagrangianHessianQuadratic_nonpos_of_upper_trace
        xStar.ofLp d.ofLp lamStar.ofLp dSeqBridge delta
        (by simpa only [WithLp.toLp_ofLp] using h_multiplier.toIsEuclideanKKTPoint)
        h_bridge_data.1 h_bridge_data.2 h_delta_pos hdSeqBridge_tendsto hdelta_tendsto h_upper
  exact
    (not_le_of_gt
      (h_sosc.lagrangianHessianQuadratic_pos d hd_linearized hd_nonzero))
      h_hessian_nonpos

end ReasLib.Optimization.Constraints.MixedConstraintProblem
