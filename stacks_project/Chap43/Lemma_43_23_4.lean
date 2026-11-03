/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearProjection.Intersection
import StacksCheckRecall

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 43.23.4: for proper closed subvarieties `Y` and `Z` of `ℙ(V)`, there is a
nonempty Zariski-open locus of closed centers `p` such that the points of `Y` whose
projection lies in the projection of `Z` are the union of `Y ∩ Z` and a closed locus
of dimension at most `dim(Y) + dim(Z) + 1 - n`. -/

