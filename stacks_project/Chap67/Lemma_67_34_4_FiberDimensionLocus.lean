/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberDimension.Locus

/-!
# Bounded fibre-dimension loci of morphisms of algebraic spaces

The set of points of an algebraic space at which a morphism has relative
dimension at most a given natural number, together with membership and
étale-preimage comparisons to the scheme-level locus.
-/

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

