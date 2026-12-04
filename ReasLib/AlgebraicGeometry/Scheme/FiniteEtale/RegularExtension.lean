/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.CodimensionOneRamification
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Codimension-one ramification and regular local rings

This module re-exports the conditions for a finite étale cover of a dense
open to be unramified or tamely ramified at the codimension-one boundary.
It also exposes locally Noetherian schemes and regular local rings, the
setting for studying extension of covers across that boundary.
-/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

end AlgebraicGeometry.Scheme.FiniteEtale
