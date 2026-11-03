/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import ReasLib.CategoryTheory.Limits.Colimit.Concrete.Finite

/-!
# Monomorphism diagrams and filtered colimits of modules

The forgetful functor from modules preserves filtered colimits.  Consequently elements have stage
representatives, and a diagram made entirely of monomorphisms has monomorphic coprojections into
its colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ModuleCat.FilteredColimits

variable {R : Type u} [Ring R]
variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable (B : J ⥤ ModuleCat.{max v u, u} R)

end ModuleCat.FilteredColimits
