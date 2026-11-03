/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Model
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived change of rings on a fixed site

A morphism of commutative structure sheaves determines extension of scalars on module sheaves.
This file exposes its canonical total left derived functor without requiring downstream files to
rebuild adjoint or derived-functor instances.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe u v w z uX vX uY vY

namespace RingedSite.Hom

section Model

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end Model

end RingedSite.Hom

namespace RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [UnivLE.{max u v, z}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable {O O' : Sheaf J RingCat.{w}}

end RingedSite.SameSite

namespace SheafOfModules.RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, z}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable {O O' : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.SameSite
