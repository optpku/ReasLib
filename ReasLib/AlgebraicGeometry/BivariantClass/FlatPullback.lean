/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.BaseChange
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.Composition
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.FlatPullback

/-!
# Flat pullback in bivariant intersection theory

This module re-exports bivariant restriction and the cycle-group formulas for
composing flat pullbacks and commuting flat pullback with proper pushforward
in a cartesian square. At the level of Chow groups, it also includes the
compatibility of flat pullback with Gysin homomorphisms for zero schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
