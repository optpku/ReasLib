/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Complex Composable Rows

This leaf owns elementary operations on the canonical `ComposableArrows.IsComplex`
predicate. It is independent of pretriangulated categories and can be imported by
any development that needs to extend a complex row on the left.
-/

open scoped ZeroObject

universe v u

namespace CategoryTheory

namespace ComposableArrows

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroMorphisms D]

namespace IsComplex

end IsComplex

end

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroMorphisms D] [Limits.HasZeroObject D]

end

end ComposableArrows

end CategoryTheory
