/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.HomCongr
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Equivalence
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.LocallyGroupoidal
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids

/-!
# Homotopy-category functor of algebraic spaces

The discrete Grothendieck construction `S_F` of an algebraic space over `S` is functorial in
morphisms of algebraic spaces. Passing to the homotopy `1`-category of `GroupoidsOver S`
identifies `1`-morphisms of the associated groupoid fibrations up to `2`-isomorphism with
morphisms of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Opposite TypeCat
open FiberedCategoryOver FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.toGroupoids

section FunctorImplementation

end FunctorImplementation

end AlgebraicGeometry.AlgebraicSpace.toGroupoids
