/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite

/-! # Global sections on a ringed site

This module reexports the basic API for sheaves of modules over a commutative ring sheaf on a
site. This includes the underlying ring sheaf, the structure sheaf as a module over itself,
and restriction of scalars along morphisms of commutative ring sheaves on the same site.
-/

@[expose] public section

open CategoryTheory

namespace SheafOfModules.RingedSite.GlobalSections

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable {O : Sheaf J CommRingCat.{u}}

end SheafOfModules.RingedSite.GlobalSections
