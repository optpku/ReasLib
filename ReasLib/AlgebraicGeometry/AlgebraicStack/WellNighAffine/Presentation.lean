/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.WellNighAffine
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Object
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OfScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Well-nigh affine algebraic stacks via affine finite locally free groupoids

An algebraic stack is well-nigh affine if and only if it is equivalent to the
quotient stack of a groupoid scheme with affine object and arrow schemes and
finite locally free source and target. Such a stack is quasi-compact, quasi-DM,
and separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry GroupoidAlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace existsAffineFiniteLocallyFreeGroupoid

end existsAffineFiniteLocallyFreeGroupoid

namespace IsWellNighAffine

end IsWellNighAffine

end AlgebraicGeometry.AlgebraicStack
