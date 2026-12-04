/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Pullback

/-!
# Quasi-coherent modules on categories fibred in groupoids

This module brings together quasi-coherent sheaves of modules, full subcategories defined by
object properties, and the pullback framework for modules on categories fibred in groupoids
over the fppf site of a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

section Pullback

variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
variable [∀ x : X.total, HasWeakSheafify
    ((fppfTopology X).over x) AddCommGrpCat.{u}]
variable [∀ x : X.total,
    ((fppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [∀ y : Y.total, HasWeakSheafify
    ((fppfTopology Y).over y) AddCommGrpCat.{u}]
variable [∀ y : Y.total,
    ((fppfTopology Y).over y).WEqualsLocallyBijective AddCommGrpCat.{u}]

end Pullback

section Quasicoherent

variable {S : Scheme.{u}} (X : GroupoidsOver S)

namespace QCoh

end QCoh

end Quasicoherent

end AlgebraicGeometry.GroupoidsOver
