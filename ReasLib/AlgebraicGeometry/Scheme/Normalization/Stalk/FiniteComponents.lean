/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Basic
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

/-!
# Normalization stalks with finite irreducible components

This leaf compares the normalization pushforward stalk with integral closures
in the total quotient ring of the reduced stalk and in the product of the
residue fields of its minimal primes.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Stalk

variable (X : Scheme.{u}) [HasFiniteIrreducibleComponentsOnCompactOpens X]
variable (x : X)

end AlgebraicGeometry.Scheme.Normalization.Stalk
