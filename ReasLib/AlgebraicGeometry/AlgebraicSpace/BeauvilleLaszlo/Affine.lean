/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszlo.GlueableFunctor

/-!
# Affine glueable algebraic spaces for a Beauville–Laszlo pair

Restricting `functor R' f` along the object property of affine glueable algebraic
spaces over `X = space R` yields a functor into the full subcategory of affine
objects of `category R' f`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

end AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing
