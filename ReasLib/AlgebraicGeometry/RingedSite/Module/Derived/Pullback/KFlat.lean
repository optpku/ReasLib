/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived pullback from K-flat models

For a morphism between commutative ringed-site presentations, pullback inverts
quasi-isomorphisms between K-flat complexes with flat terms.  Such models form a denominator
cover, so they compute the unbounded total left derived pullback.  The public API retains both
the abstract definedness statement and its canonical computation isomorphism.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace modulePullbackToDerived

end modulePullbackToDerived

namespace modulePullbackDerived.KFlat

end modulePullbackDerived.KFlat

namespace modulePullbackDerived.BoundedAbove

end modulePullbackDerived.BoundedAbove
end RingedSite.Hom
