/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective sheaves of modules

This file records the injectivity behavior of the canonical inclusion of module sheaves into
module presheaves on an arbitrary site.
-/

@[expose] public section

open CategoryTheory

universe u v w z

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

/-! The section-level consequence belongs next to the injectivity bridge rather than to a
particular geometric site. -/

-- This is a Prop-valued preservation instance; its deferred proof is the only `sorryAx` debt.

end SheafOfModules
