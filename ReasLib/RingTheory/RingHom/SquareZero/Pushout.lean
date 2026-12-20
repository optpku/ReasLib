/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.RingTheory.RingHom.SquareZero.Diagram
public import ReasLib.RingTheory.RingHom.SquareZero.Split

/-!
# Pushout of a square-zero A-algebra extension along a coefficient map

Given 0 → M → B' → B → 0 and c : M →ₗ[B] N, the coefficient pushout constructs
B'_1 = (N × B')/M with M antidiagonally embedded, as a square-zero
A-algebra extension of B by N.
-/

@[expose] public section

noncomputable section

universe u

open TrivSqZeroExt

namespace RingHom.SquareZeroExtension

variable {A B M N : Type u}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

-- Local instance justification (instance diamond): `TrivSqZeroExt.commRing` needs `Module Bᵐᵒᵖ N`; a global opposite-module instance on raw types diamonds.
local instance : Module Bᵐᵒᵖ N := moduleMulOpposite B N
-- Local instance justification (instance diamond): `TrivSqZeroExt.commRing` needs `IsCentralScalar B N`; a global centrality instance on raw types diamonds.

end SquareZeroExtension

end RingHom
