/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.AlgebraicGeometry.Scheme.ArtinApproximation.Etale.Existence
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Point

/-!
# Imports for two-stage Artin approximation

This module re-exports the imports for étale Artin approximation of scheme
morphisms and adic completion of local rings. It also exposes the lifting
criterion for points in scheme pullbacks, where a pair lifts precisely when
the two points have the same image in the base.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.ArtinApproximation

end AlgebraicGeometry.ArtinApproximation
