/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated same-site change of rings

The same-site derived extension of scalars is definitionally a bundled module pullback.  These
bridges keep the pullback triangulation owner visible to typeclass search at the source-facing
`SameSite.pullbackDerived` API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom.pullbackOfModel

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end RingedSite.Hom.pullbackOfModel

namespace RingedSite.SameSite.pullbackDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [UnivLE.{max u v, z}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable {O O' : Sheaf J RingCat.{w}}

end RingedSite.SameSite.pullbackDerived

namespace SheafOfModules.RingedSite.SameSite.pullbackDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O O' : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.SameSite.pullbackDerived
