/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Additive noise in semidiscrete inverse problems

The semistochastic data model expresses a datum as the image of the true
input under a continuous linear forward operator plus a specified noise
vector. The predicate and its simplification lemma expose this equation
for a fixed datum and noise realization.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

namespace FilterRegularization

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The semidiscrete semistochastic data model is the noisy data equation `d = K fTrue + η`. -/
abbrev HasSemistochasticDataModel (K : H →L[ℝ] F) (fTrue : H) (d η : F) : Prop :=
  d = K fTrue + η

/-- The semistochastic data model holds exactly when the datum is the forward image
of the true input plus the additive noise. -/
@[simp] theorem hasSemistochasticDataModel_iff
    (K : H →L[ℝ] F) (fTrue : H) (d η : F) :
    HasSemistochasticDataModel K fTrue d η ↔ d = K fTrue + η :=
  Iff.rfl

end FilterRegularization
