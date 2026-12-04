/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Theory
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Tensor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tensor product imports for Chern classes

This module re-exports the operational first Chern class interface and the
Chern class interfaces for fixed and varying rank. It also brings in tensor
products of finite locally free scheme modules, including the setting in
which the rank of a tensor product is the product of the ranks.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ChernClass.Theory

end ChernClass.Theory

end AlgebraicGeometry
