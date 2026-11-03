/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FilteredColimit.Mono
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat modules and filtered colimits

Filtered colimits of flat modules are flat.  The cocone theorem is the reusable core statement;
the named instance specializes it to the canonical colimit chosen by the category-theory API.

@stack 05UT
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ModuleCat.FilteredColimits

variable {R : Type u} [CommRing R]
variable {J : Type v} [SmallCategory J]
variable (F : J ⥤ ModuleCat.{max v u, u} R)

end ModuleCat.FilteredColimits
