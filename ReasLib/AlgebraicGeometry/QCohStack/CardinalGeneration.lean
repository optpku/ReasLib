/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.QCohStack
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration.Stack
public import ReasLib.CategoryTheory.Fibered.FullSubcategory.Stack
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Cardinal bounds for quasi-coherent sheaves in fibered categories

This module collects the category of schemes over a base equipped with quasi-coherent sheaves
and the modules for pullback and descent of cardinal generation bounds. It also re-exports
fiberwise criteria for full subcategories of stacks and smallness of object properties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

noncomputable section

universe u

namespace AlgebraicGeometry.QCohStack.Cardinal

end AlgebraicGeometry.QCohStack.Cardinal
