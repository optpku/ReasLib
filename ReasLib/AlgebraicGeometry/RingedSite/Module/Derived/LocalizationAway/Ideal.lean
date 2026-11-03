/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived.LocalizationAway
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u v w z

namespace RingedSite.Hom.ModuleDerived.LocalizationAway

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, z}]

namespace IsVanishingAt

end IsVanishingAt

end RingedSite.Hom.ModuleDerived.LocalizationAway
