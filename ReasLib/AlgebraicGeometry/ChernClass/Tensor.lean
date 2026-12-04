/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChernClass.Total
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.SplittingPrinciple

/-!
# Splitting principle imports for tensor-product Chern classes

This module re-exports the total Chern class interface and the projective
bundle and invertible-quotient filtration imports for the splitting
principle. Such filtrations let one express tensor-product Chern class
formulas in terms of first Chern classes of line bundles.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u v w x y z

namespace AlgebraicGeometry.ChernClass.TotalChernClass

end AlgebraicGeometry.ChernClass.TotalChernClass
