/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.LocalRing.Module
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.RingTheory.FittingIdeal.Basic
public import ReasLib.RingTheory.FittingIdeal.LocallyFree

/-!
# Frobenius and tools for studying freeness

This module re-exports facts about Frobenius and the restriction and extension of
scalars along ring homomorphisms. It also provides ideal filtrations, criteria for
freeness over local rings, and the Fitting ideal API for finite modules.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace Module

end Module
