/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.FactorSwap
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward


/-!
# Product-scheme prerequisites and Chow pushforward

This module re-exports the cycle-level imports for products of schemes over a field,
including proper pushforward on cycles. It also re-exports proper pushforward on
relative Chow groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
