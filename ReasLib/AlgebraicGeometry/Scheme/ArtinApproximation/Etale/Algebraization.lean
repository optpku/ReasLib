/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.AlgebraicGeometry.Scheme.ArtinApproximation.Etale.CommonNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Point

/-!
# Imports for étale algebraization

This module gathers imports for common étale neighborhoods, scheme fibers,
adic completion of local rings, and finite-type morphisms. It also re-exports
the criterion that two points over the same base point admit a common lift to
the scheme pullback.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.ArtinApproximation

end AlgebraicGeometry.ArtinApproximation
