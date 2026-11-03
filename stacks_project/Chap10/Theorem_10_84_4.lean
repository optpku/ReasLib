/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DirectSumDevissage.Basic
public import ReasLib.Algebra.Module.CountablyGenerated.Operations
public import ReasLib.Algebra.Module.CountablyGenerated.Submodule
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Projection
import StacksCheckRecall

@[expose] public section

/-!
# Theorem 10.84.4

@stack 058X

The source theorem is the closure of internal direct sums of countably generated modules under
direct summands. The transfinite projection-stable block construction belongs to its proof, while
the split-map and complemented-submodule formulations form the reusable statement API.
-/

universe u v x

section

variable {R : Type u} [Ring R]
variable {M P : Type v}
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup P] [Module R P]

namespace Module

end Module

end

