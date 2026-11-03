/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.StabilizerLocus
import StacksCheckRecall

/-!
# Openness of the automorphism-group isomorphism locus

For a representable unramified morphism with proper target inertia, the
stabilizer-preserving locus is open and its inertia comparison is an equivalence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.AlgebraicStack
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.Inertia
open scoped Bicategory

universe u

/- Lemma 101.45.4 (1): the automorphism-group isomorphism locus of a
representable unramified morphism with proper target inertia is open. -/

/- Lemma 101.45.4 (2): the canonical inertia comparison over an open
substack occupying the automorphism-group isomorphism locus is an equivalence. -/

