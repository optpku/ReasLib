/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallFunctoriality
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Finite
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Absolute normalization of algebraic stacks

An algebraic stack with finitely many irreducible components on compact opens has a
chosen absolute normalization `normalization X` and a canonical 1-morphism
`normalizationTo X`, obtained by normalizing a chosen surjective smooth scheme atlas,
lifting the kernel-pair groupoid structure maps uniquely through algebraic-space
normalization, and passing to the quotient stack.
-/

@[expose] public section

-- Public normalization constructions retain their private atlas data.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.GroupoidAlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack
