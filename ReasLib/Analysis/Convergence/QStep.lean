/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.QOrder
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Abel

/-!
# Step lengths under Q-superlinear convergence

The reverse triangle inequality bounds the deviation of step length divided
by current norm error from one by the first-order Q-error ratio. Under
Q-superlinear convergence the normalized step lengths therefore tend to one
along indices with nonzero error. The convergence holds along `atTop` when
the current error is eventually nonzero.
-/

public section

open Filter

universe u

namespace QConvergence

variable {E : Type u} [NormedAddCommGroup E]

/-- When the current error is nonzero, the reverse triangle inequality bounds the absolute defect
of the normalized step ratio from `1` by the first-order Q-error ratio. -/
lemma abs_stepRatio_sub_one_le_qErrorRatio {x : ℕ → E} {xStar : E} {k : ℕ}
    (hk : x k ≠ xStar) :
    |‖x (k + 1) - x k‖ / ‖x k - xStar‖ - 1| ≤ qErrorRatio x xStar 1 k := by
  have hnorm_pos : 0 < ‖x k - xStar‖ := by
    exact norm_pos_iff.2 (sub_ne_zero.mpr hk)
  have htriangle :
      |‖x (k + 1) - x k‖ - ‖x k - xStar‖| ≤ ‖x (k + 1) - xStar‖ := by
    -- Use the reverse triangle inequality on
    -- `(x (k + 1) - x k)` and `-(x k - xStar)`.
    have haux :
        |‖x k - x (k + 1)‖ - ‖x k - xStar‖| ≤
          ‖(x k - x (k + 1)) - (x k - xStar)‖ := by
      exact abs_norm_sub_norm_le (x k - x (k + 1)) (x k - xStar)
    have hnorm :
        ‖(x k - x (k + 1)) - (x k - xStar)‖ = ‖x (k + 1) - xStar‖ := by
      have hvec : (x k - x (k + 1)) - (x k - xStar) = xStar - x (k + 1) := by
        abel_nf
      rw [hvec, norm_sub_rev]
    calc
      |‖x (k + 1) - x k‖ - ‖x k - xStar‖|
        = |‖x k - x (k + 1)‖ - ‖x k - xStar‖| := by
            rw [norm_sub_rev]
      _ ≤ ‖(x k - x (k + 1)) - (x k - xStar)‖ := haux
      _ = ‖x (k + 1) - xStar‖ := hnorm
  calc
    |‖x (k + 1) - x k‖ / ‖x k - xStar‖ - 1|
      = |(‖x (k + 1) - x k‖ - ‖x k - xStar‖) / ‖x k - xStar‖| := by
          rw [show (1 : ℝ) = ‖x k - xStar‖ / ‖x k - xStar‖ by
            rw [div_self hnorm_pos.ne']]
          rw [sub_div]
    _ = |‖x (k + 1) - x k‖ - ‖x k - xStar‖| / ‖x k - xStar‖ := by
          rw [abs_div, abs_of_pos hnorm_pos]
    _ ≤ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ := by
          exact div_le_div_of_nonneg_right htriangle hnorm_pos.le
    _ = qErrorRatio x xStar 1 k := by
          have hpow : Real.rpow ‖x k - xStar‖ 1 = ‖x k - xStar‖ := Real.rpow_one _
          rw [qErrorRatio_apply, hpow]

/-- Along a filter `l`, if the first-order Q-error ratio tends to zero and the current
error is eventually nonzero, then the normalized step lengths tend to `1`. -/
theorem tendsto_stepRatio_of_qErrorRatio (l : Filter ℕ) (x : ℕ → E) (xStar : E)
    (hratio : Tendsto (qErrorRatio x xStar 1) l (nhds 0))
    (hne : ∀ᶠ k in l, x k ≠ xStar) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖) l (nhds 1) := by
  have hbound :
      ∀ᶠ k in l,
        ‖‖x (k + 1) - x k‖ / ‖x k - xStar‖ - 1‖ ≤ qErrorRatio x xStar 1 k := by
    filter_upwards [hne] with k hk
    simpa only [Real.norm_eq_abs] using abs_stepRatio_sub_one_le_qErrorRatio hk
  have hdefect :
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖ - 1) l (nhds 0) :=
    squeeze_zero_norm' hbound hratio
  simpa using
    hdefect.add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) l (nhds 1))

/-- For a Q-superlinearly convergent sequence, the normalized step lengths tend to `1`
along the restriction of `atTop` to indices with nonzero current error. -/
theorem stepRatio_tendsto_one_restricted {E : Type u}
    [NormedAddCommGroup E] (x : ℕ → E) (xStar : E)
    (hq : HasQSuperlinearConvergenceTo x xStar) :
    Tendsto
      (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖)
      (atTop ⊓ principal {k | x k ≠ xStar})
      (nhds 1) := by
  apply tendsto_stepRatio_of_qErrorRatio
  · exact hq.ratio_tendsto.mono_left inf_le_left
  · exact Filter.le_principal_iff.mp inf_le_right

/-- If a sequence converges Q-superlinearly and its current error is eventually nonzero,
then its normalized step lengths tend to `1`. -/
theorem stepRatio_tendsto_one {E : Type u}
    [NormedAddCommGroup E] (x : ℕ → E) (xStar : E)
    (hq : HasQSuperlinearConvergenceTo x xStar)
    (hne : ∀ᶠ k in atTop, x k ≠ xStar) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖) atTop (nhds 1) := by
  -- Collapse the restricted filter to `atTop` using the eventual nonvanishing tail.
  simpa [inf_eq_left.2 (by rwa [Filter.le_principal_iff] : atTop ≤ principal {k | x k ≠ xStar})] using
    stepRatio_tendsto_one_restricted (x := x) (xStar := xStar) hq

end QConvergence
