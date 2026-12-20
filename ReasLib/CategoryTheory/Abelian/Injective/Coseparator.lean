/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Generator.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective coseparators

An injective coseparator packages the two properties commonly needed by duality arguments:
morphisms into the chosen object detect maps, and maps into it extend across monomorphisms.  The
package is deliberately an explicit parameter, since an injective coseparator is not canonical.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- An object which is both injective and a coseparator. -/
@[stacks 01DQ "dualizing injective target"]
structure InjectiveCoseparator where
  /-- The underlying object. -/
  obj : C
  /-- The underlying object is injective. -/
  injective : Injective obj
  /-- Morphisms into the underlying object detect equality. -/
  isCoseparator : IsCoseparator obj

attribute [instance] InjectiveCoseparator.injective

end CategoryTheory
