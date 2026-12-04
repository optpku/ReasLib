/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.KrullDimension
public import ReasLib.RingTheory.Completion.Dimension
public import ReasLib.RingTheory.Excellent
public import ReasLib.RingTheory.Ideal.MinimalPrime.TopDimension
public import ReasLib.RingTheory.Normal.Ring

/-!
# Ingredients for Hartshorne–Lichtenbaum vanishing

This module brings together local cohomological dimension, Krull dimension for
maximal-ideal completions, and the ring-theoretic notions of excellence and normality.
It also reexports the set of minimal primes whose quotients have the same Krull
dimension as the original ring.
-/

@[expose] public section

open IsLocalRing

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
