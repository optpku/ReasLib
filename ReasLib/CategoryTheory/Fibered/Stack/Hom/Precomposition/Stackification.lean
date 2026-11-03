/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Precomposition
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stackification and Hom precomposition

This leaf contains only the stackification-specific consequence for the generic
stack-to-ambient precomposition functor. Explicit quasi-inverse lift data live in
`StackOver.Hom.PrecompLift`.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Hom

end CategoryTheory
