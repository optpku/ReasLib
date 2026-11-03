/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import ReasLib.CategoryTheory.Abelian.Injective.Characterizations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Characterizations of injective modules

@stack 0AVD

This leaf translates categorical characterizations of injective objects into the traditional
module-level predicate.
-/

@[expose] public section

open CategoryTheory ModuleCat

universe u v

namespace Module

variable (R : Type u) [Ring R] (J : Type v) [AddCommGroup J] [Module R J]

end Module
