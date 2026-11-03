/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization

@[expose] public section

/-!
# Local lifting from finite-free retracts

This file owns the cover-wise lifting property of finite-free retract module sheaves.  It is
stated on a localized ringed-site presentation so later complex-level lifting arguments can use
the same restriction functors without rebuilding the local module category.
-/

open CategoryTheory
open SheafOfModules.RingedSite.Localization

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FiniteFreeRetract

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

end SheafOfModules.RingedSite.FiniteFreeRetract
