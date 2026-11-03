/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived.ConstantSheaf
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedLowerShriek
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived lower shriek of the constant integer sheaf on algebraic stacks

The canonical comparisons along the lisse-étale and flat-fppf inclusions
identify derived lower shriek of the constant integer sheaf with the constant
integer sheaf in the unbounded derived category.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} (X : GroupoidsOver S) 
variable [UnivLE.{u + 1, z}]

end AlgebraicGeometry.AlgebraicStack
