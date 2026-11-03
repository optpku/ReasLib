/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.FixedRank
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.RankLocus
public import Mathlib.Algebra.Group.Center

/-!
# Chern classes from a rank decomposition

Operational classes on the clopen rank loci of a finite locally free module
glue degreewise to global classes.  Rankwise finite sums also define elements
of completed Chow cohomology, without a global bound on the occurring ranks.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

end AlgebraicGeometry.ChernClass
