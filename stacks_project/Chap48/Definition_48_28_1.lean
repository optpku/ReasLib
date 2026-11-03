/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap48.Definition_48_28_1_RelativeDualizingComplex
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

/- Definition 48.28.1: for a flat, locally finitely presented morphism `f : X ⟶ S`,
a relative dualizing complex records an `S`-perfect complex `K` together with a map from
`δ_*𝒪_X` to the pullback of `K` along the first projection whose induced internal-Hom map
is an isomorphism. -/

