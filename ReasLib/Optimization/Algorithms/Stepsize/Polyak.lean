/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Polyak's stepsize rule

For a nonzero chosen subgradient, Polyak's rule divides the difference between
the real part of the current objective value and the supplied optimal value by
the squared subgradient norm. The convention at the zero subgradient is a
stepsize of one.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/-- Polyak's stepsize rule assigns to a point x, an optimal value fOpt, and a chosen subgradient
vector g the quotient ((f x).toReal - fOpt) / (norm g) ^ 2 when the norm of g is nonzero, and the
fallback value 1 when the norm of g is zero. -/
def polyak_stepsize (f : E → EReal) (fOpt : ℝ) (x g : E) : ℝ :=
  if ‖g‖ = 0 then 1 else ((f x).toReal - fOpt) / ‖g‖ ^ (2 : ℕ)

/-- If the chosen subgradient vector is zero, Polyak's stepsize rule returns the fallback value
1. -/
@[simp] theorem polyak_stepsize_zero
    (f : E → EReal) (fOpt : ℝ) (x : E) :
    polyak_stepsize f fOpt x (0 : E) = 1 := by
  simp [polyak_stepsize]

/-- For a nonzero chosen subgradient vector, Polyak's stepsize rule is the quotient
((f x).toReal - fOpt) / (norm g) ^ 2. -/
theorem polyak_stepsize_of_ne_zero
    (f : E → EReal) (fOpt : ℝ) (x g : E) (hg : g ≠ 0) :
    polyak_stepsize f fOpt x g = ((f x).toReal - fOpt) / ‖g‖ ^ (2 : ℕ) := by
  have hnorm : ‖g‖ ≠ 0 := by
    intro hnorm
    apply hg
    exact norm_eq_zero.mp hnorm
  simp [polyak_stepsize, hnorm]

end

