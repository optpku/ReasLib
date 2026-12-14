/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.MatlisDuality.Completion
public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Artinian.Module

/-!
# Imports for Artinianness of injective hulls

This module re-exports the completion and Artinian criterion imports for
Matlis duality. It also exposes the theory of Artinian modules, whose
descending chains of submodules stabilize.
-/

@[expose] public section

universe u v

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
