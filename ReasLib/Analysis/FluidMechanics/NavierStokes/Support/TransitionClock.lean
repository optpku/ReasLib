/-
Source: https://github.com/openai/math
Adapted from openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
The common transition occurs in the following files under lean/OAI/MathematicalPhysics/
* AlternatingFlow/Profiles.lean
* RapidForcing/Model.lean and RapidForcing/Profiles.lean
* NavierStokes/Material/Clock.lean and NavierStokes/BalancedTransport/Loading.lean
-/

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # A smooth transition on the middle half of a time interval -/

namespace OAI

open scoped ContDiff

/-- The smooth clock is stationary on both outer quarters of the unit interval. -/
noncomputable def transitionClock (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

namespace transitionClock

theorem smooth : ContDiff ℝ ∞ transitionClock := by
  unfold transitionClock
  fun_prop

theorem zero {t : ℝ} (ht : t ≤ 1 / 4) : transitionClock t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem one {t : ℝ} (ht : 3 / 4 ≤ t) : transitionClock t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem nonneg (t : ℝ) : 0 ≤ transitionClock t := Real.smoothTransition.nonneg _

theorem le_one (t : ℝ) : transitionClock t ≤ 1 := Real.smoothTransition.le_one _

theorem mem (t : ℝ) : transitionClock t ∈ Set.Icc 0 1 :=
  ⟨nonneg t, le_one t⟩

theorem monotone : Monotone transitionClock := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

end transitionClock

end OAI
