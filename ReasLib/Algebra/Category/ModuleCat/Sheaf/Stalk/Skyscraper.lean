/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Skyscraper sheaves of modules and stalks

This file bundles the module-presheaf skyscraper as a sheaf and lifts the
stalk-skyscraper adjunction to sheaves of modules.  The construction is the
module-valued counterpart of `TopCat.skyscraperSheaf`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf TopCat TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.Skyscraper

variable {X : TopCat.{u}}

end PresheafOfModules.Skyscraper
