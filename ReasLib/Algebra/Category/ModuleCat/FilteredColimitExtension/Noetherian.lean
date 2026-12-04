/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Finitely generated modules over Noetherian rings

This module re-exports Noetherian rings and modules and the finite-limit theory
of finitely generated modules over a Noetherian ring. It also re-exports additive
functors, preservation of filtered colimits, and whiskering of natural
transformations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v

namespace ModuleCat

end ModuleCat
