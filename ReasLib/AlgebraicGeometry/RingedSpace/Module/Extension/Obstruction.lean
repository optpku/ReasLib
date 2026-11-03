/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension.Compatible

/-!
# Obstructions to maps of mixed-scalar module extensions

Endpoint maps between two extensions along a first-order thickening determine a Baer
difference. When their infinitesimal-map square commutes, this difference descends to an
extension over the source ringed space and gives an obstruction in degree-one `Ext`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace (Modules)
open CategoryTheory.Abelian (Ext)
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ModuleExtension

variable {X X' : RingedSpace.{u}} {i : X ⟶ X'}

section

variable [IsFirstOrderThickening i]

end

variable [IsFirstOrderThickening i]

variable [HasExt.{u} X.Modules]

end AlgebraicGeometry.RingedSpace.Hom.ModuleExtension
