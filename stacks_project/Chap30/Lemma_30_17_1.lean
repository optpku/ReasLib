/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.SerreCriterion
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Lemma 30.17.1: for a proper morphism `X → Spec(R)` with `R` Noetherian and an invertible
`𝒪_X`-module `L`, ampleness of `L`, eventual vanishing of higher cohomology after high
positive twists for every coherent module, and positive-twist `H^1`-vanishing for every
quasi-coherent ideal sheaf are equivalent. -/

