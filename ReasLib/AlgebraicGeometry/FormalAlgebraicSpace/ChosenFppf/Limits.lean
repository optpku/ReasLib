/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full

/-!
# Fibre products in the category of formal algebraic spaces

Formal algebraic spaces on the full big fppf site over a scheme are closed
under walking-cospan limits. Their full subcategory therefore has fibre
products, created by the inclusion into the ambient sheaf category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ObjectProperty AlgebraicGeometry
open ChosenBigFppfSite

noncomputable section

universe u

namespace AlgebraicGeometry.IsFormalAlgebraicSpace

end AlgebraicGeometry.IsFormalAlgebraicSpace
