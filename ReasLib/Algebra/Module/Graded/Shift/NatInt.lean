/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Shift
public import ReasLib.Algebra.Module.Graded.NatToInt
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integer shifts under nonnegative graded actions

Translation of an integer-indexed module grading preserves the action of a
nonnegatively graded algebra.
-/

@[expose] public section

namespace GradedModule

universe uR uA uM

variable {R : Type uR} {A : Type uA} {M : Type uM}
variable [Semiring R] [AddCommMonoid A] [Module R A]
variable [AddCommMonoid M] [Module R M] [SMul A M]

end GradedModule
