/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.RingTheory.AdicCompletion.Congruence

/-!
# Finite type and adic congruence in Artin approximation

This module re-exports the theory of Noetherian schemes and finite-type morphisms,
including the pointwise condition on affine neighborhoods and the characterization by
quasi-compactness and local finite type. It also exports the extension of powers of
the defining ideal to an adic completion, which gives the ideals for congruence there.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.ArtinApproximation

end AlgebraicGeometry.ArtinApproximation
