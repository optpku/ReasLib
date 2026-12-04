/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.ZeroScheme
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation

/-!
# Bivariant commutation imports for zero schemes

This module combines the general bivariant commutation interface with the
zero-scheme interface. The latter re-exports restriction and the Chow group
results for commutation of zero-scheme Gysin maps with one another and
compatibility with flat pullback and proper pushforward.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
