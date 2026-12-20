/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.JointPMF
public import Mathlib.Order.Filter.Extr

/-!
# Maximum a posteriori estimation for a joint PMF

Given an observation with positive second-marginal mass, a maximum a posteriori
estimate is a maximizer of the conditional first-coordinate mass function.
`IsMAPEstimator` expresses this maximization over all first-coordinate values.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4.
-/

public section

noncomputable section

namespace ProbabilityTheory.JointPmf

universe v w

variable {α : Type v} {β : Type w}

/-- At an observation `y` of nonzero second-marginal mass, `xMap` is a maximum a posteriori
estimator for `joint` if it maximizes `condFstGivenSnd joint y hy` over all candidates. -/
abbrev IsMAPEstimator (joint : PMF (α × β)) (y : β) (hy : sndMarginal joint y ≠ 0)
    (xMap : α) : Prop :=
  IsMaxOn (condFstGivenSnd joint y hy) Set.univ xMap

/-- At an observation `y` of nonzero second-marginal mass, `xMap` satisfies `IsMAPEstimator`
if and only if it maximizes the conditional first-coordinate PMF over all candidates. -/
theorem isMAPEstimator_iff (joint : PMF (α × β)) (y : β) (hy : sndMarginal joint y ≠ 0)
    (xMap : α) :
    IsMAPEstimator joint y hy xMap ↔ IsMaxOn (condFstGivenSnd joint y hy) Set.univ xMap :=
  Iff.rfl

end ProbabilityTheory.JointPmf
