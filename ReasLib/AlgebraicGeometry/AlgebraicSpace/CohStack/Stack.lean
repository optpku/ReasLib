/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Category
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids

/-!
# Imports for the stack of flat modules with proper support

This module brings together the fpqc topology, sites on over categories, and
stacks in groupoids. It also re-exports the category of families over test
schemes whose modules on the corresponding base changes are finitely presented,
flat over the test scheme, and have proper support.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.CohStack
