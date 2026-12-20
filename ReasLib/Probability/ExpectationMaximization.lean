/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import ReasLib.Probability.ExpectationMaximization.Likelihood
import ReasLib.Analysis.Convex.MulLog

/-!
# Discrete expectation maximization

A parameterized joint probability mass function determines the observed
marginal and, for observations of positive mass, the posterior law of the
hidden variable. On a finite hidden space, the observed log-likelihood
decomposes into the posterior average of the complete-data log-likelihood
(the Q-function) minus the posterior average of the conditional
log-likelihood. Both averages use the posterior at the current parameter.

An EM update globally maximizes the Q-function and a trajectory repeats
these updates from a specified start. When the candidate has positive
joint mass on the support of the current posterior, increasing the
Q-function can only increase or preserve the observed log-likelihood.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators

namespace DiscreteEM

universe u v w

variable {Theta : Type u} {X : Type v} {Y : Type w}

/-- The real-valued posterior weights over the finite hidden space sum to `1`. -/
theorem sum_posteriorPmf_toReal_eq_one
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) :
    ∑ x, (posteriorPmf joint theta y hy x).toReal = 1 := by
  have hMass : ∑ x, posteriorPmf joint theta y hy x = 1 := by
    simpa [posteriorPmf_apply] using posteriorPmf_mass_eq_one joint theta y hy
  -- Convert the finite `ENNReal` normalization of the posterior into a real-valued one.
  calc
    ∑ x, (posteriorPmf joint theta y hy x).toReal =
        ENNReal.toReal (∑ x, posteriorPmf joint theta y hy x) := by
      symm
      exact ENNReal.toReal_sum fun x _ => PMF.apply_ne_top (posteriorPmf joint theta y hy) x
    _ = 1 := by rw [hMass, ENNReal.toReal_one]

/-- Positive real reference posterior mass implies positive real candidate posterior mass
when the candidate joint mass is nonzero on the reference posterior support. -/
theorem posteriorPmf_toReal_pos_of_reference_pos
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0)
    {x : X} :
    0 < (posteriorPmf joint thetaV y hV x).toReal →
      0 < (posteriorPmf joint theta y hy x).toReal := by
  intro hx
  have href_ne_zero : posteriorPmf joint thetaV y hV x ≠ 0 := by
    -- A strictly positive real coercion comes from a nonzero posterior mass.
    intro hzero
    simp [hzero] at hx
  have hjoint_ne_zero : joint theta (x, y) ≠ 0 :=
    hSupport x href_ne_zero
  have hpost_ne_zero : posteriorPmf joint theta y hy x ≠ 0 := by
    -- The support hypothesis keeps the normalized candidate posterior nonzero.
    rw [posteriorPmf_apply]
    exact ENNReal.div_ne_zero.2 ⟨hjoint_ne_zero, PMF.apply_ne_top (observedPmf joint theta) y⟩
  -- Convert the nonzero `ENNReal` posterior mass back to positive real form.
  exact ENNReal.toReal_pos_iff.mpr
    ⟨pos_iff_ne_zero.mpr hpost_ne_zero, PMF.apply_lt_top (posteriorPmf joint theta y hy) x⟩

/-- With nonzero observed mass at both parameters and nonzero candidate joint mass on the
reference posterior support, the entropy correction at `theta` is at most its value
at `thetaV`. Both corrections use the reference posterior weights. -/
theorem hFunction_le_self
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0) :
    hFunction joint theta thetaV y hy hV ≤ hFunction joint thetaV thetaV y hV hV := by
  rw [hFunction_def, hFunction_def]
  simp_rw [conditionalLogLikelihood_def]
  refine Real.sum_mul_log_le_sum_mul_log_self
    (fun x ↦ (posteriorPmf joint thetaV y hV x).toReal)
    (fun x ↦ (posteriorPmf joint theta y hy x).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_
  · rw [sum_posteriorPmf_toReal_eq_one joint thetaV y hV,
      sum_posteriorPmf_toReal_eq_one joint theta y hy]
  · intro x hx
    exact posteriorPmf_toReal_pos_of_reference_pos joint theta thetaV y hy hV hSupport hx

/-- If the reference observed mass at `y` is nonzero and candidate joint mass is nonzero on
the reference posterior support, an increase in `qFunction` from `thetaV` to `theta`
implies a nondecrease in the observed-data log-likelihood at `y`. -/
theorem observedLogLikelihood_ge_of_qFunction_ge
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0)
    (hQ : qFunction joint theta thetaV y hV ≥ qFunction joint thetaV thetaV y hV) :
    observedLogLikelihood joint theta y ≥ observedLogLikelihood joint thetaV y := by
  have hy : observedPmf joint theta y ≠ 0 :=
    observedPmf_ne_zero_of_posterior_support joint theta thetaV y hV hSupport
  have hSelfSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint thetaV (x, y) ≠ 0 := by
    intro x hx hJoint
    exact hx <| by simp [posteriorPmf_apply, hJoint]
  calc
    observedLogLikelihood joint thetaV y
        = qFunction joint thetaV thetaV y hV - hFunction joint thetaV thetaV y hV hV := by
      exact observedLogLikelihood_eq_qFunction_sub_hFunction_of_nonvanishing
        joint thetaV thetaV y hV hV hSelfSupport
    _ ≤ qFunction joint theta thetaV y hV - hFunction joint thetaV thetaV y hV hV := by
      exact sub_le_sub_right hQ _
    _ ≤ qFunction joint theta thetaV y hV - hFunction joint theta thetaV y hy hV := by
      exact sub_le_sub_left (hFunction_le_self joint theta thetaV y hy hV hSupport) _
    _ = observedLogLikelihood joint theta y := by
      exact (observedLogLikelihood_eq_qFunction_sub_hFunction_of_nonvanishing
        joint theta thetaV y hy hV hSupport
      ).symm

/-- A one-step discrete EM update from `thetaV` to `thetaNext` for the observed datum
`y` consists of a nonvanishing observed mass at `thetaV` together with `thetaNext`
maximizing `qFunction` on `Set.univ`. -/
@[expose]
def IsUpdate
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (thetaV thetaNext : Theta) : Prop :=
  ∃ hV : observedPmf joint thetaV y ≠ 0,
    IsMaxOn (fun theta ↦ qFunction joint theta thetaV y hV) Set.univ thetaNext

/-- An EM update holds exactly when the observed mass at `thetaV` is nonzero and
`thetaNext` globally maximizes the corresponding Q-function. -/
theorem isUpdate_iff
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (thetaV thetaNext : Theta) :
    IsUpdate joint y thetaV thetaNext ↔
      ∃ hV : observedPmf joint thetaV y ≠ 0,
        IsMaxOn (fun theta ↦ qFunction joint theta thetaV y hV) Set.univ thetaNext := by
  -- This is just the definitional expansion of the packaged one-step update relation.
  rfl

/-- An EM sequence starts at the prescribed initial guess and every successive pair
of iterates satisfies the one-step EM update relation. -/
@[expose]
def IsTrajectory
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (theta0 : Theta) (theta : ℕ → Theta) :
    Prop :=
  theta 0 = theta0 ∧ ∀ v, IsUpdate joint y (theta v) (theta (v + 1))

/-- An EM trajectory holds exactly when `theta` starts at `theta0` and satisfies the
one-step EM update relation at every natural-number index. -/
theorem isTrajectory_iff
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (theta0 : Theta) (theta : ℕ → Theta) :
    IsTrajectory joint y theta0 theta ↔
      theta 0 = theta0 ∧ ∀ v, IsUpdate joint y (theta v) (theta (v + 1)) := by
  -- This is just the definitional expansion of the packaged EM sequence predicate.
  rfl

/-- An `IsTrajectory` witness records the prescribed initial guess at index `0`. -/
theorem IsTrajectory.initial
    [Fintype X] {joint : Theta → PMF (X × Y)} {y : Y} {theta0 : Theta} {theta : ℕ → Theta}
    (hseq : IsTrajectory joint y theta0 theta) :
    theta 0 = theta0 := by
  -- Normalize the sequence predicate once, then project the initial-value field.
  exact (isTrajectory_iff joint y theta0 theta).mp hseq |>.1

/-- An `IsTrajectory` witness records the one-step EM update relation at every index. -/
theorem IsTrajectory.step
    [Fintype X] {joint : Theta → PMF (X × Y)} {y : Y} {theta0 : Theta} {theta : ℕ → Theta}
    (hseq : IsTrajectory joint y theta0 theta) (v : ℕ) :
    IsUpdate joint y (theta v) (theta (v + 1)) := by
  -- Normalize the sequence predicate once, then project the recurrence field at `v`.
  exact (isTrajectory_iff joint y theta0 theta).mp hseq |>.2 v

/-- A one-step EM update exposes the M-step maximization clause for some witness
`hV : observedPmf joint thetaV y ≠ 0`. -/
theorem IsUpdate.isMaxOn
    [Fintype X] {joint : Theta → PMF (X × Y)} {y : Y} {thetaV thetaNext : Theta}
    (hstep : IsUpdate joint y thetaV thetaNext) :
    ∃ hV : observedPmf joint thetaV y ≠ 0,
      IsMaxOn (fun theta ↦ qFunction joint theta thetaV y hV) Set.univ thetaNext := by
  -- Normalize the step predicate once, then expose its existential witness unchanged.
  exact (isUpdate_iff joint y thetaV thetaNext).mp hstep

end DiscreteEM
