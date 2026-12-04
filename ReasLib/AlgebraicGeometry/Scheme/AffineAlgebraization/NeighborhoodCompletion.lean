/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodComparison
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.PrincipalFiniteLocalCohomology
public import Mathlib.Algebra.Regular.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.CanonicalExistence
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Order.WithBotTop

/-!
# Neighborhood completion in affine algebraization

This module re-exports the diagram of sections over open neighborhoods of the restricted
closed fiber in an affine algebraization setup. It also exports the comparison from
neighborhood sections to sections on the infinitesimal thickenings of a closed subscheme,
along with Serre's regularity and depth conditions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open localCohomology

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

end AlgebraicGeometry.AffineAlgebraizationSetup
