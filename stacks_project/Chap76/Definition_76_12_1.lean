/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood
public import stacks_project.Chap76.Definition_76_12_1_Neighbourhood
import StacksCheckRecall

open CategoryTheory

universe u

/- The source uses orders `n ≥ 1`; the natural-number indexed construction
also defines order zero. First order is exactly `n = 1`. -/

/- Definition 76.12.1: if `i : Z ⟶ X` is an immersion of algebraic spaces, then
its `n`th infinitesimal neighbourhood is the closed subspace of the coborder
open cut out by the `(n + 1)`st power of the coborder kernel ideal. The case
`n = 1` is the first-order infinitesimal neighbourhood, and `fromSource i n` is
the `n`th-order thickening of `Z` over `X`. -/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom.InfinitesimalNeighbourhood
open SheafOfModules.RingedSite

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]

