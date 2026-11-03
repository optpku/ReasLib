/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat.Coproduct
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Cochain
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Monoidal
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback on good flat models

The termwise pullback of complexes has a canonical tensor comparison. After passage to the
homotopy category, its invertibility is the exact proof boundary needed to restrict pullback to a
strong monoidal functor on K-flat complexes with flat terms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom.modulePullbackHomotopy

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

namespace TensorComparison

end TensorComparison

namespace goodModels

end goodModels

end RingedSite.Hom.modulePullbackHomotopy
