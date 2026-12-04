/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition.Reduced

/-!
# Locally Noetherian schemes and the Serre conditions for reducedness

This module re-exports locally Noetherian schemes and the ring-level material
on reducedness and Serre's conditions. The ring imports include notation for
`(R₀)` and `(S₁)`, the conditions of regularity at primes of height zero and
depth at least one at primes of positive height, respectively.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme
