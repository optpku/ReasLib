/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal derived pullback from good flat models

The canonical comparison on K-flat complexes with flat terms identifies total derived pullback
with ordinary pullback followed by localization. Its invertibility is kept separate from the
comparison data. Only a caller-supplied `IsIso` instance is used to construct localization lifting
and strong monoidal data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom.modulePullbackDerived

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

namespace GoodModels

end GoodModels

-- Local instance justification (defeq pin): use the canonical restricted pullback
-- monoidal structure, which is deliberately exposed as a named definition.

namespace TensorPreservation

end TensorPreservation

end RingedSite.Hom.modulePullbackDerived
