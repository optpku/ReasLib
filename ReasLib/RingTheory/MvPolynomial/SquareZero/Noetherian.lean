/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.Topology.NoetherianSpace
public import ReasLib.RingTheory.MvPolynomial.SquareZero
public import ReasLib.Topology.Artinian

/-!
# Square-zero polynomial quotients and finiteness conditions

This module re-exports the quotient of a multivariate polynomial ring by
the squares of its variables and the corresponding universal lift for algebra
maps. It also brings together zero-dimensional ring theory and the
Noetherian and Artinian conditions on topological spaces.
-/

@[expose] public section

universe u v

namespace MvPolynomial.SquareZero

variable {σ : Type u} {k : Type v} [Field k]

end MvPolynomial.SquareZero
