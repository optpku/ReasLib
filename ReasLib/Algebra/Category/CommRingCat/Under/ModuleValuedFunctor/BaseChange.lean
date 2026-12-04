/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for base change of module-valued functors

This module re-exports adequacy and linear adequacy, the extension and
restriction of scalars for modules, and the category of commutative rings
under a fixed base ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

variable {A A' : CommRingCat.{u}}

namespace ModuleValuedFunctor

end ModuleValuedFunctor

