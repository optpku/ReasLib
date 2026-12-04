/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Artinian.Module

/-!
# Artinian modules and ideal-power torsion

This module re-exports Mathlib's theory of Artinian modules, whose descending
chains of submodules stabilize. It also re-exports injective hulls, predicates for
annihilation by powers of an ideal, and the quotient comparison for Noetherian
adic completion.
-/

@[expose] public section

universe u v w

namespace Module

end Module
