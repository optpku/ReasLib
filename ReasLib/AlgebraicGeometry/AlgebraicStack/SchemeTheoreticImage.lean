/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom

/-!
# Scheme-theoretic images of morphisms of algebraic stacks

A scheme-theoretic image is a least closed-immersion factorization, with
factorization and comparison squares interpreted up to 2-isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Bicategory
open CategoryTheory.FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

namespace AlgebraicGeometry.AlgebraicStack

namespace IsSchemeTheoreticImage

end IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicStack
