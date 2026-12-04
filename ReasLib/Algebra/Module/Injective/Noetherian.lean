/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Indecomposable
public import ReasLib.Algebra.Module.Injective.Prime
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Injective modules and Noetherian rings

This module reexports definitions of Noetherian rings and modules alongside
results on endomorphisms of indecomposable injective modules. Its imports also
provide injective hulls, localization at prime ideals, and residue fields.
-/

@[expose] public section

universe u v w

