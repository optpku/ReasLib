/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.Order.WithBotTop
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Krull dimension and local-cohomological dimension

This module re-exports the Krull dimension of modules, which measures the
lengths of chains of primes in their support. It also exposes the
local-cohomological dimension of a finitely generated ideal, defined using
the degrees in which local cohomology of the ring vanishes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCategory

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A]

end Ideal.LocalCohomology
