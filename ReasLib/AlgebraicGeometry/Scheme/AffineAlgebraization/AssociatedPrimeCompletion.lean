/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodComparison
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Neighborhood
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.CanonicalExistence
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.RingTheory.Spectrum.Prime.AssociatedSubset
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.Depth
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.Order.WithBotTop

/-!
# Associated primes and neighborhood completion

This module re-exports the affine algebraization setup and the construction of
section diagrams over neighborhoods of a closed support. The ring-theoretic
imports provide associated primes, subsets of the prime spectrum defined by
associated primes, and depth and localization tools.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.AffineAlgebraizationSetup
