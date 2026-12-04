/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Direct sums and injective modules

This module re-exports the construction and universal property of direct sums
of modules, including the canonical map from a direct sum of submodules to
their ambient module. It also re-exports the extension property defining
injective modules, Baer's criterion, and the definitions for Noetherian rings.
-/

@[expose] public section

universe u v w

