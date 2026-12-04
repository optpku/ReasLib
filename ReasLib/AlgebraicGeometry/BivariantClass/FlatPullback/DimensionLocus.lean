/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection.RelativeDimensionLocus
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction

/-!
# Flat pullback and relative dimension loci

This module re-exports the relative-dimension-locus module for local complete
intersections, the bivariant flat pullback module, and the constructions for
restricting schemes over a base to open subschemes and forming base changes.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom

end AlgebraicGeometry.BivariantClass
