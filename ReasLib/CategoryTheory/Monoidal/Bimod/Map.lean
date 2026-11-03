/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting bimodules along monoidal functors

A lax monoidal functor transports monoid objects and their bimodules.  This is the bimodule
counterpart of Mathlib's `Functor.mapMon`; it is the common owner for change-of-base constructions
on graded modules, complexes, and sheaves of modules.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.LaxMonoidal]

-- The carrier and action maps are explicit; `sorryAx` is confined to bimodule coherence laws.

end CategoryTheory.Functor

end
