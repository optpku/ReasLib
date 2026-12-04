/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RelativeCycle
public import ReasLib.AlgebraicGeometry.RelativeCycle.Operations

/-!
# Relative cycles and closed immersions

This module re-exports the theory of closed immersions together with relative
cycles, whose fibre cycles are compatible with specialization along discrete
valuation rings. It also exports restriction to opens, flat pullback, and
proper pushforward for families of fibre cycles.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
