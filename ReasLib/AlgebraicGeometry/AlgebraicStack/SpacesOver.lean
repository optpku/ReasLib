/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
import ReasLib.AlgebraicGeometry.AlgebraicStack.Representable.Faithful

/-!
# The 2-category of algebraic spaces over an algebraic stack

For an algebraic stack `Y`, `SpacesOver Y` is the full sub-2-category of the
pseudo slice over `Y` on morphisms of algebraic stacks that are representable
by algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace SpacesOver

end SpacesOver

namespace SpacesOver

end SpacesOver

end AlgebraicGeometry
