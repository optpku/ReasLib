/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property.Presheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.FiberIsoClasses

/-!
# Morphism properties and fiberwise isomorphism classes

Compatible small presentations of the fiberwise isomorphism-class presheaves
of setoid fibrations preserve base-change-stable, fppf-target-local morphism
properties for maps representable by algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

end AlgebraicGeometry.Groupoids.Hom
