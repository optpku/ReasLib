/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange
public import ReasLib.CategoryTheory.Fibered.InSets.Slice
public import stacks_project.Chap65.Definition_65_6_3_Hom
public import stacks_project.Chap65.Lemma_65_6_2_OfOver

/-!
# Categories fibred in groupoids representable by algebraic spaces

An algebraic space over a scheme `S` determines a category fibred in groupoids
over `Over S` by the discrete Grothendieck construction of its functor of points.
A morphism of such fibrations is representable by algebraic spaces when every
slice base change is equivalent to an algebraic space over `S` mapping to the
test scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver BasedFunctor BasedNatIso
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicSpace

end AlgebraicSpace

open AlgebraicSpace

section

variable {S : Scheme.{u}}

end

end AlgebraicGeometry
