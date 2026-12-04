/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Essential
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Primary torsion and injective modules

This module re-exports primary components, whose elements are annihilated
by some power of a fixed ideal. It also collects the extension property for
injective modules, Baer's criterion, and the definitions for Noetherian rings.
-/

@[expose] public section

universe u v

