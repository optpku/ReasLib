/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The reciprocal real-power epigraph

For an arbitrary real exponent `p`, this module defines the constrained
epigraph of `x ↦ 1 / Real.rpow x p` on the open positive ray.
The membership lemma expresses the two coordinate inequalities
`0 < x` and `t ≥ 1 / Real.rpow x p` directly.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 5.
-/

@[expose] public section

/-- For a real exponent `p`, the epigraph of `x ↦ 1 / Real.rpow x p` on the open positive
ray, where the height function is viewed as `WithTop ℝ`-valued. -/
noncomputable abbrev Real.invRpowEpigraph (p : ℝ) : Set (ℝ × ℝ) :=
  constrainedEpigraph (Set.Ioi (0 : ℝ))
    (fun x : ℝ ↦ ((1 / Real.rpow x p : ℝ) : WithTop ℝ))

/-- For any real `p`, a point `(x, t)` belongs to the reciprocal real-power epigraph exactly
when `x` is positive and `t` is at least `1 / Real.rpow x p`. -/
@[simp] theorem Real.mem_invRpowEpigraph_iff {p x t : ℝ} :
    (x, t) ∈ Real.invRpowEpigraph p ↔
      0 < x ∧ t ≥ 1 / Real.rpow x p := by
  rw [Real.invRpowEpigraph, mem_constrainedEpigraph_iff, WithTop.coe_le_coe]
  rfl
