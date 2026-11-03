/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Size
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Affine formal algebraic spaces on a chosen big fppf site

Affine formal algebraic spaces are represented by directed systems of affine
objects with thickening transitions and satisfy the fixed-site presentation
condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsAffineFormalAlgebraicSpace

end IsAffineFormalAlgebraicSpace

end AlgebraicGeometry
