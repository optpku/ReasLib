/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Property.Composition
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

/-!
# Products of transferred morphism properties of algebraic spaces

The transfer of a morphism property of algebraic spaces to presheaf morphisms
is closed under binary products of maps when the property is stable under
base change, fppf local on the target, and stable under composition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
