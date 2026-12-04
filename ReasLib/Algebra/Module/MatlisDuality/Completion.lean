/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.IdealPowerTorsion.Action
public import ReasLib.Algebra.Module.Injective.MaximalIdeal
public import ReasLib.Algebra.Module.MatlisDuality.Artinian

/-!
# Imports for adic completion in Matlis duality

This module re-exports the action of an adic completion on modules whose
elements are annihilated by powers of the defining ideal. It also collects
imports on maximal-ideal torsion in injective hulls, lengths of injective
hulls, and relative reflexivity.
-/

@[expose] public section

universe u v

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
