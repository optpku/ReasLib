/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Property
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Presheaf

/-!
# Morphism properties of presheaves and their groupoid fibrations

A morphism of presheaves representable by algebraic spaces has a morphism
property if and only if its canonical associated morphism of groupoid
fibrations has that property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

end AlgebraicGeometry.Groupoids.Hom
