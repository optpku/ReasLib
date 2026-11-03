/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FunctorPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification

/-!
# Quotient stacks with small Hom types

The small groupoid-valued functor of points gives a prestack and an fppf quotient stack
in the original universe of categories fibred in groupoids over the base scheme.
-/

@[expose] public section

-- Exposed constructions use private endpoint and functor laws in their proof fields.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits Opposite AlgebraicSpace
open scoped Bicategory Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient

end AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient
