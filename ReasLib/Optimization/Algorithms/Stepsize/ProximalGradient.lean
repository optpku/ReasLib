/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Data.Real.Positive

/-!
# Constant curvature rules for proximal gradient

An admissible constant curvature for nonconvex proximal gradient is positive
and strictly greater than half the smoothness bound `L_f`. The module also
defines the exact constant schedule `L_k = L_f` for all iterations. Since the
schedule has positive values, this identity supplies `L_f` as a positive
parameter for the proximal-gradient operator and residual.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

/-- An admissible constant parameter for the nonconvex proximal-gradient stepsize strategy is
a positive real value strictly greater than half the nonnegative smoothness bound. -/
abbrev ProximalGradientConstantStepsizeParameter (Lf : NNReal) :=
  { barL : Set.Ioi (0 : ℝ) // (Lf : ℝ) / 2 < (barL : ℝ) }

namespace ProximalGradientConstantStepsizeParameter

/-- An admissible constant parameter is strictly greater than half the smoothness bound. -/
theorem lower_bound {Lf : NNReal} (barL : ProximalGradientConstantStepsizeParameter Lf) :
    (Lf : ℝ) / 2 < (barL : ℝ) :=
  barL.2

end ProximalGradientConstantStepsizeParameter

/-- The exact constant proximal-gradient stepsize schedule has `L_k = L_f` for every
iteration `k`. -/
def uses_proximal_gradient_Lf_stepsize_rule (Lf : NNReal) (L : ℕ → PosReal) : Prop :=
  ∀ k : ℕ, (L k : ℝ) = (Lf : ℝ)

-- Proof sketch: evaluate the constant-rule owner at `k = 0`; since `L 0` is a `PosReal`, the
-- identity `L_0 = L_f` transfers positivity to `L_f`.
/-- The exact constant stepsize rule `L_k = L_f` forces the smoothness constant `L_f` to be
positive. -/
theorem uses_proximal_gradient_Lf_stepsize_rule_lf_pos
    {Lf : NNReal} {L : ℕ → PosReal}
    (hL_rule : uses_proximal_gradient_Lf_stepsize_rule Lf L) :
    0 < (Lf : ℝ) := by
  have hL0 := hL_rule 0
  simpa [hL0] using (L 0).prop

namespace uses_proximal_gradient_Lf_stepsize_rule

/-- The smoothness constant `L_f` of an exact constant schedule as a positive stepsize,
for use in the proximal-gradient operator and its residual. -/
abbrev stepsize
    {Lf : NNReal} {L : ℕ → PosReal}
    (hL_rule : uses_proximal_gradient_Lf_stepsize_rule Lf L) : PosReal :=
  ⟨Lf, uses_proximal_gradient_Lf_stepsize_rule_lf_pos hL_rule⟩

/-- The positive stepsize supplied by the exact constant rule coerces to `L_f`. -/
@[simp] theorem coe_stepsize
    {Lf : NNReal} {L : ℕ → PosReal}
    (hL_rule : uses_proximal_gradient_Lf_stepsize_rule Lf L) :
    ((hL_rule.stepsize : PosReal) : ℝ) = (Lf : ℝ) :=
  rfl

end uses_proximal_gradient_Lf_stepsize_rule
