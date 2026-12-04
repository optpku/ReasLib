/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension
public import ReasLib.AlgebraicGeometry.BivariantClass.Vanishing
public import ReasLib.AlgebraicGeometry.ChowGroup.ClosedCover
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.VectorBundle

/-!
# Closed covers and localized Chern class constructions

This module re-exports the Chow group interface for covers by two closed subschemes,
together with the bivariant theory of localized extensions and vanishing. It also
exports perfect derived modules, derived pullback, and the single-degree vector
bundle conditions with prescribed fiber rank or a pointwise rank bound.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
