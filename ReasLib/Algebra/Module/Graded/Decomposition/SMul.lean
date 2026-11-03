/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coordinates of a graded scalar action

This leaf owns the convolution-coordinate statements for a scalar action on a direct-sum graded
module.  The core theorems use a unique-fibre hypothesis at the requested degree; the cancellation
corollaries are convenience surfaces for the common additive-action cases.  Keeping this separate
from `GradedModule.MapsTo` avoids confusing a decomposition calculation with map data.
-/

@[expose] public section

noncomputable section

universe i j u v a b

namespace DirectSum

variable {ιA : Type i} {ιM : Type j} {A : Type u} {M : Type v}
variable {σA : Type a} {σM : Type b}
variable [DecidableEq ιM] [VAdd ιA ιM]
variable [AddCommMonoid M]
variable [SetLike σM M] [AddSubmonoidClass σM M]

end DirectSum

end
