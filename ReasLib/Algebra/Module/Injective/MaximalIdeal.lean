/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Directed
public import ReasLib.Algebra.Module.Injective.KernelAnnihilator
public import ReasLib.Algebra.Module.Injective.Essential
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.LocalRing.Quotient

/-!
# Maximal-ideal powers and injective modules

This module re-exports local-ring quotients by positive powers of the
maximal ideal, together with the construction that views the elements of a
module killed by the kernel of a ring surjection as a module over the target
ring. It also re-exports the supremum of the submodules annihilated by
successive positive powers of an ideal.
-/

@[expose] public section

universe u v

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
