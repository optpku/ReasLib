/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.InvariantMorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.InvariantBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Functoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StackInSets.Functoriality
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Associator
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit

/-!
# Base change of quotient stacks

The quotient of an invariant base change forms the canonical two-cartesian square
with the original quotient and the stacks of points of the two base spaces.
-/

@[expose] public section

-- Exposed square data reference private comparison constructions and their laws.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
