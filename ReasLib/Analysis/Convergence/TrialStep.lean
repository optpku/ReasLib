/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.QRate
public import ReasLib.Analysis.Convergence.QOrder

/-!
# Superlinear convergence of trial steps

A trial step is superlinearly convergent when the ratio of the trial-point
error to the current iterate error tends to zero. This is equivalent to a
little-o error estimate when, eventually, every trial point from an iterate
at the limit also equals the limit. When the full step is eventually taken,
the trial-step ratio is the first-order Q-error ratio on that tail, yielding
Q-superlinear convergence for iterates that converge to the proposed limit.
-/

public section

noncomputable section

open Filter Asymptotics

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- The trial-step error ratio is the norm error at `x k + d k` divided by the norm error at
`x k`, both relative to `xStar`. The quotient uses totalized real division, so it is zero
when the current error vanishes. -/
@[expose] def trialStepErrorRatio (x d : ℕ → E) (xStar : E) : ℕ → ℝ :=
  fun k ↦ ‖x k + d k - xStar‖ / ‖x k - xStar‖

/-- At index `k`, the trial-step error ratio is the trial-point norm error divided by the
current norm error. -/
@[simp] theorem trialStepErrorRatio_apply (x d : ℕ → E) (xStar : E) (k : ℕ) :
    trialStepErrorRatio x d xStar k = ‖x k + d k - xStar‖ / ‖x k - xStar‖ := rfl

/-- The displacements `d` give superlinearly convergent trial steps for the iterates `x`
relative to `xStar` when the totalized ratio `‖x k + d k - xStar‖ / ‖x k - xStar‖`
tends to zero along `atTop`. -/
@[expose] def HasSuperlinearlyConvergentStep (x d : ℕ → E) (xStar : E) : Prop :=
  Tendsto (trialStepErrorRatio x d xStar) atTop (nhds (0 : ℝ))

/-- Trial steps are superlinearly convergent exactly when the explicit norm-error quotient
tends to zero. -/
theorem hasSuperlinearlyConvergentStep_iff (x d : ℕ → E) (xStar : E) :
    HasSuperlinearlyConvergentStep x d xStar ↔
      Tendsto (fun k ↦ ‖x k + d k - xStar‖ / ‖x k - xStar‖) atTop (nhds (0 : ℝ)) :=
  Iff.rfl

/-- If eventually each trial point equals `xStar` whenever the current iterate does, the
trial-step ratio tends to zero exactly when the trial-point error is little-o of the current
iterate error. -/
theorem hasSuperlinearlyConvergentStep_iff_isLittleO
    (x d : ℕ → E) (xStar : E)
    (hzero : ∀ᶠ k in atTop, x k = xStar → x k + d k = xStar) :
    HasSuperlinearlyConvergentStep x d xStar ↔
      (fun k ↦ ‖x k + d k - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  have hnorm :
      ∀ᶠ k in atTop, ‖x k - xStar‖ = 0 → ‖x k + d k - xStar‖ = 0 :=
    hzero.mono fun k hk hkNorm ↦ by
      rw [norm_eq_zero] at hkNorm ⊢
      exact sub_eq_zero.2 (hk (sub_eq_zero.1 hkNorm))
  change Tendsto (fun k ↦ ‖x k + d k - xStar‖ / ‖x k - xStar‖) atTop (nhds (0 : ℝ)) ↔
      (fun k ↦ ‖x k + d k - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖
  exact (isLittleO_iff_tendsto' hnorm).symm

/-- Superlinearly convergent trial steps give superlinear convergence of iterates tending
to `xStar` if the full step is eventually taken and trial points eventually have zero error
whenever the current iterate does. -/
theorem HasSuperlinearlyConvergentStep.toHasSuperlinearConvergenceTo
    {x d : ℕ → E} {xStar : E}
    (h : HasSuperlinearlyConvergentStep x d xStar)
    (hx : Tendsto x atTop (nhds xStar))
    (hzero : ∀ᶠ k in atTop, x k = xStar → x k + d k = xStar)
    (hupdate : ∀ᶠ k in atTop, x (k + 1) = x k + d k) :
    HasSuperlinearConvergenceTo x xStar := by
  have hlittle :
      (fun k ↦ ‖x k + d k - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ :=
    (hasSuperlinearlyConvergentStep_iff_isLittleO x d xStar hzero).1 h
  have hnum :
      (fun k ↦ ‖x k + d k - xStar‖) =ᶠ[atTop] fun k ↦ ‖x (k + 1) - xStar‖ := by
    filter_upwards [hupdate] with k hk
    simp [hk]
  exact
    { tendsto := hx
      isLittleO := hlittle.congr' hnum (EventuallyEq.refl _ _) }

/-- If the full step `x (k + 1) = x k + d k` is eventually taken, the trial-step ratio
eventually equals the first-order totalized Q-error ratio. Thus superlinearly convergent trial
steps give Q-superlinear convergence of iterates tending to `xStar`. -/
theorem HasSuperlinearlyConvergentStep.toHasQSuperlinearConvergenceTo
    {x d : ℕ → E} {xStar : E}
    (h : HasSuperlinearlyConvergentStep x d xStar)
    (hx : Tendsto x atTop (nhds xStar))
    (hupdate : ∀ᶠ k in atTop, x (k + 1) = x k + d k) :
    HasQSuperlinearConvergenceTo x xStar := by
  have hratio :
      (qErrorRatio x xStar 1) =ᶠ[atTop] trialStepErrorRatio x d xStar := by
    filter_upwards [hupdate] with k hk
    have hone : Real.rpow ‖x k - xStar‖ (1 : ℝ) = ‖x k - xStar‖ := Real.rpow_one _
    rw [qErrorRatio_apply, trialStepErrorRatio_apply, hone, hk]
  exact
    { tendsto := hx
      ratio_tendsto := Tendsto.congr' hratio.symm h }

/-- For iterates tending to `xStar`, superlinearly convergent trial steps are equivalent
to superlinear convergence of the iterates if the full step is eventually taken and trial
points eventually have zero error whenever the current iterate does. -/
theorem hasSuperlinearlyConvergentStep_iff_hasSuperlinearConvergenceTo
    {x d : ℕ → E} {xStar : E}
    (hx : Tendsto x atTop (nhds xStar))
    (hzero : ∀ᶠ k in atTop, x k = xStar → x k + d k = xStar)
    (hupdate : ∀ᶠ k in atTop, x (k + 1) = x k + d k) :
    HasSuperlinearlyConvergentStep x d xStar ↔ HasSuperlinearConvergenceTo x xStar := by
  constructor
  · intro h
    exact h.toHasSuperlinearConvergenceTo hx hzero hupdate
  · intro h
    have hnum :
        (fun k ↦ ‖x (k + 1) - xStar‖) =ᶠ[atTop] fun k ↦ ‖x k + d k - xStar‖ := by
      filter_upwards [hupdate] with k hk
      simp [hk]
    have hlittle :
        (fun k ↦ ‖x k + d k - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ :=
      h.isLittleO.congr' hnum (EventuallyEq.refl _ _)
    exact (hasSuperlinearlyConvergentStep_iff_isLittleO x d xStar hzero).2 hlittle
