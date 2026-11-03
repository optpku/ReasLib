/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import ReasLib.CategoryTheory.Limits.Colimit.Representable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite modules and filtered colimits

@stack 0G8N
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits Opposite

universe u v

namespace Module.Finite

variable {R : Type u} [Ring R]

end Module.Finite
