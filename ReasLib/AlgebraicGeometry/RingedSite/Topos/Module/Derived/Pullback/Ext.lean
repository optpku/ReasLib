/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback.CellModel
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.CellModel
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-!
# Derived pullback and extension groups

This module re-exports the cell replacement machinery for derived inverse image of module
complexes on ringed topoi and the general construction of left derived functors using cell
replacements. It also exposes the notation for derived extension groups, whose elements
are morphisms into shifts of the target in the derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open scoped DerivedExt
noncomputable section

universe uX vX uY vY w
namespace RingedSite.ToposHom.DerivedPullback

-- Local instance justification (defeq pin): the cell localization and the extension classification must use the same standard derived-category dictionary.

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JX.HasSheafCompose (forget RingCat.{w})]
  [JY.HasSheafCompose (forget RingCat.{w})]
variable [HasSheafify JX AddCommGrpCat.{w}] [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasSheafify JY AddCommGrpCat.{w}] [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}

variable [hX : UnivLE.{max uX vX, w}] [hY : UnivLE.{max uY vY, w}]

end RingedSite.ToposHom.DerivedPullback
