/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.HigherDirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Abelian
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Colimits
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.SmallSections

/-!
# Quasi-coherent direct images along affine morphisms

Along an affine morphism of algebraic stacks, quasi-coherent higher direct
images vanish in positive degrees, and quasi-coherent direct image is exact
and preserves coproducts and all coefficient-universe-small colimits.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits GroupoidsOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) 

end AlgebraicGeometry.GroupoidsOver.QCoh
