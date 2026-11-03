/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.CategoryTheory.Fibered.Groupoids.KernelPair.Operations
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic.Construction

/-!
# Recovering an arrow from the kernel pair of a quotient atlas

The prestack of a groupoid in algebraic spaces has sheaves of morphisms. Its
stackification is therefore fully faithful. We lift the inverse of the kernel-pair
comparison through that actual functor and extract its underlying `R`-point.
The first kernel-pair projection is the target and the second is the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver.Groupoids Opposite BasedNatIso
open BasedCategory.PseudoPullback
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)

end AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient
