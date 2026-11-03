/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.AbsoluteNoetherianApproximation

/-!
# Absolute Noetherian approximation of algebraic spaces

Compatibility names and typed checks for directed finite-type approximations
over the spectrum of the integers.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The spectrum of the universe-`u` lift of `ℤ`. -/
abbrev specULiftInt : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ))

end AlgebraicGeometry.AlgebraicSpace
