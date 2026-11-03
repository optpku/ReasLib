/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler

/-!
# Tail Invariance of the Mittag-Leffler Condition

The Mittag-Leffler condition on a sequential inverse system is invariant under deleting any
finite initial segment.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [Category.{v} A] [HasImages A]

namespace IsMittagLeffler

end IsMittagLeffler

end CategoryTheory.SequentialInverseSystem
