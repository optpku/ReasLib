/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ZMod
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.KanExtension
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose

/-!
# Small étale pullback with `ZMod n` coefficients

This module reexports ordinary and derived inverse image for sheaves of
`ZMod n`-modules. It brings together the pointwise left Kan extension
setup for small étale pullback, colimits of modules, and the comparison
of sheaf inverse image with change of coefficient category.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
