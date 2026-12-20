/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReasLib.Topology.MetricSpace.InfDist
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Convergence rates from one-step norm errors

Linear convergence combines convergence to a specified point with a fixed
one-step contraction of the norm errors, either at every index or
eventually. Superlinear convergence uses a little-o bound on the next
error relative to the current one. Quadratic convergence uses a big-O
bound relative to its square and implies superlinear convergence. A
uniform contraction of the norm errors also suffices to prove ordinary
convergence.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- A sequence converges linearly to `xStar` when it converges to `xStar` and admits a
uniform one-step contraction factor strictly between `0` and `1`. -/
structure HasLinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop where
  tendsto : Tendsto x atTop (𝓝 xStar)
  contraction :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖

/-- Linear convergence to `xStar` is equivalent to convergence together with a
single contraction factor in `(0, 1)` bounding the next error at every index. -/
theorem hasLinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    HasLinearConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖) :=
  ⟨fun h ↦ ⟨h.tendsto, h.contraction⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A sequence converging to `xStar` converges linearly if its distance to `xStar`
contracts at every step by a fixed factor `c` in `(0, 1)`. -/
def HasLinearConvergenceTo.ofDistContraction {x : ℕ → E} {xStar : E}
    (h : Tendsto x atTop (𝓝 xStar)) (c : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hcontract : ∀ k : ℕ, dist (x (k + 1)) xStar ≤ c * dist (x k) xStar) :
    HasLinearConvergenceTo x xStar :=
  ⟨h, ⟨c, hc, by simpa only [dist_eq_norm] using hcontract⟩⟩

/-- A sequence converges eventually linearly to `xStar` when it converges to `xStar` and,
from some index onward, admits a uniform one-step contraction factor strictly between `0`
and `1`. -/
structure HasEventuallyLinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop where
  tendsto : Tendsto x atTop (𝓝 xStar)
  eventualContraction :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖

/-- Eventual linear convergence to `xStar` is equivalent to convergence together with a
single contraction factor in `(0, 1)` bounding the next error for all sufficiently large indices. -/
theorem hasEventuallyLinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    HasEventuallyLinearConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∃ c ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖) :=
  ⟨fun h ↦ ⟨h.tendsto, h.eventualContraction⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Linear convergence at every index gives eventual linear convergence to the same limit
with the same contraction factor. -/
def HasEventuallyLinearConvergenceTo.ofLinear {x : ℕ → E} {xStar : E}
    (h : HasLinearConvergenceTo x xStar) : HasEventuallyLinearConvergenceTo x xStar := by
  refine ⟨h.tendsto, ?_⟩
  obtain ⟨c, hc, hcontract⟩ := h.contraction
  exact ⟨c, hc, Filter.Eventually.of_forall hcontract⟩

/-- A sequence converges superlinearly to `xStar` when it converges to `xStar` and its
next-step error is little-o of the current error. -/
structure HasSuperlinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop where
  tendsto : Tendsto x atTop (𝓝 xStar)
  isLittleO : (fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖

/-- Superlinear convergence to `xStar` is equivalent to convergence together with the
little-o bound of the next norm error by the current norm error along `atTop`. -/
theorem hasSuperlinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    HasSuperlinearConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      ((fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖) :=
  ⟨fun h ↦ ⟨h.tendsto, h.isLittleO⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A sequence converges quadratically to `xStar` when it converges to `xStar` and its
next-step error is `O(‖x k - xStar‖^2)` along `atTop`. -/
structure HasQuadraticConvergenceTo (x : ℕ → E) (xStar : E) : Prop where
  tendsto : Tendsto x atTop (𝓝 xStar)
  isBigO : (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ ^ (2 : ℕ)

/-- Quadratic convergence to `xStar` is equivalent to convergence together with a big-O
bound of the next norm error by the square of the current norm error along `atTop`. -/
theorem hasQuadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    HasQuadraticConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      ((fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ ^ (2 : ℕ)) :=
  ⟨fun h ↦ ⟨h.tendsto, h.isBigO⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A sequence converging to `xStar` converges quadratically if eventually its next norm error
is bounded by a fixed real multiple `C` of the square of its current norm error. -/
def HasQuadraticConvergenceTo.ofEventuallyBound {x : ℕ → E} {xStar : E}
    (h : Tendsto x atTop (𝓝 xStar)) (C : ℝ)
    (hbound : ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (2 : ℕ)) :
    HasQuadraticConvergenceTo x xStar := by
  refine ⟨h, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [hbound] with k hk
  simpa only [Real.norm_of_nonneg (norm_nonneg (x (k + 1) - xStar)),
    Real.norm_of_nonneg (sq_nonneg ‖x k - xStar‖)] using hk

/-- Quadratic convergence implies superlinear convergence to the same limit because the
squared norm error is little-o of the norm error as it tends to zero. -/
def HasSuperlinearConvergenceTo.ofQuadratic {x : ℕ → E} {xStar : E}
    (h : HasQuadraticConvergenceTo x xStar) : HasSuperlinearConvergenceTo x xStar := by
  have herr := tendsto_iff_norm_sub_tendsto_zero.mp h.tendsto
  have hsq : (fun r : ℝ ↦ r ^ (2 : ℕ)) =o[𝓝 0] fun r ↦ r :=
    Asymptotics.isLittleO_pow_id (by decide)
  exact ⟨h.tendsto, h.isBigO.trans_isLittleO (hsq.comp_tendsto herr)⟩

/-- A sequence converges to `xStar` if its norm errors contract at every step by a fixed
factor `q` with `0 ≤ q < 1`. -/
theorem tendsto_of_norm_error_contracts
    {x : ℕ → E} {xStar : E} {q : ℝ}
    (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1)
    (hcontraction : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖) :
    Tendsto x atTop (𝓝 xStar) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Metric.infDist_singleton, dist_eq_norm] using
    (Metric.tendsto_infDist_zero_of_contracts (C := {xStar}) (xₙ := x)
      hq_nonneg hq_lt_one (by simpa only [Metric.infDist_singleton, dist_eq_norm] using hcontraction))

/-- A convergent sequence converges superlinearly if its next error is bounded by
its current error times a nonnegative factor tending to zero. -/
theorem HasSuperlinearConvergenceTo.ofTendstoFactor
    {x : ℕ → E}
    {xStar : E}
    {a : ℕ → ℝ}
    (hTendsto : Tendsto x atTop (𝓝 xStar))
    (haTendsto : Tendsto a atTop (𝓝 0))
    (haNonneg : ∀ k : ℕ, 0 ≤ a k)
    (hBound : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ a k * ‖x k - xStar‖) :
    HasSuperlinearConvergenceTo x xStar := by
  refine ⟨hTendsto, Asymptotics.IsLittleO.of_bound ?_⟩
  intro c hc
  have haSmallAbs : ∀ᶠ k in atTop, |a k| < c := by
    -- Send the scalar factor into the `c`-ball around `0`, then drop the absolute value using
    -- the recorded nonnegativity of `a k`.
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using
      haTendsto.eventually (Metric.ball_mem_nhds (0 : ℝ) hc)
  filter_upwards [haSmallAbs] with k hk
  have hak : a k ≤ c := by
    have hak_lt : a k < c := by
      simpa [abs_of_nonneg (haNonneg k)] using hk
    exact le_of_lt hak_lt
  have hstep :
      ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖ := by
    calc
      ‖x (k + 1) - xStar‖ ≤ a k * ‖x k - xStar‖ := hBound k
      _ ≤ c * ‖x k - xStar‖ := by
            exact mul_le_mul_of_nonneg_right hak (norm_nonneg _)
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hstep
