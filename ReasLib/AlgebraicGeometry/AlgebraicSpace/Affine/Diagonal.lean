/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute

/-!
# Affine permanence for morphisms of algebraic spaces

An affine composite of algebraic spaces may be cancelled when the second map
has affine or separated relative diagonal. Morphisms from affine algebraic
spaces to spaces with affine absolute diagonal or absolute separation are affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Affine

end Affine

end AlgebraicGeometry.AlgebraicSpace
