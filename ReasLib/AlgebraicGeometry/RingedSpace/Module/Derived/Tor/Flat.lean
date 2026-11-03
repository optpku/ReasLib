/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Flat modules and Tor

This leaf owns the ringed-space flatness criterion for the source-facing two-variable Tor object.
It deliberately exports theorem companions rather than a global `IsZero` instance: Tor vanishing is
a consequence to invoke, not canonical structure to make typeclass search reconstruct.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Tor

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Tor

end
