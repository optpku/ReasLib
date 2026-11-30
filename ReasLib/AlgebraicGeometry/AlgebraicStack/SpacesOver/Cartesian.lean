/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Category
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SpacesOver
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct

/-!
# Algebraic spaces over an algebraic stack, as a cartesian homotopy category

The 1-category of morphisms of algebraic stacks representable by algebraic
spaces, obtained as the homotopy category of `SpacesOver`, carries finite
products given by identity morphisms and chosen 2-fibre products.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.SpacesOver

section PairingImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end PairingImplementation

end AlgebraicGeometry.SpacesOver
