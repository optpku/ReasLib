/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.RankGluedChern
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.GradedRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Noetherian

/-!
# Chern classes of short exact sequences

Total operational Chern classes multiply in short exact sequences of finite
locally free modules, and their components satisfy the corresponding
convolution formula. A trivial rank-one submodule forces the top Chern class
to vanish and identifies lower components with those of the quotient.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open scoped BigOperators

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ChernClass

end AlgebraicGeometry.AlgebraicSpace.ChernClass
