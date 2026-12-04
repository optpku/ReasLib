/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Prestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent prerequisites for algebraic spaces over schemes

This module re-exports the category of algebraic spaces over schemes and the prestack
framework for descent of morphisms. It also exposes the categorical framework for
descent data on sites.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

end AlgebraicGeometry.AlgebraicSpace.Spaces
