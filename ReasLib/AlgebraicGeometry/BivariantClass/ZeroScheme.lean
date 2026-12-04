/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Pushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Commutativity

/-!
# Bivariant and Gysin imports for zero schemes

This module re-exports the bivariant restriction module together with
the Chow group modules on compatibility of Gysin maps with proper
pushforward and flat pullback, and on commutativity of Gysin maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
