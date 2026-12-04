/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.ChernClassCap
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.FormulaMap

/-!
# Imports for projective-bundle Chern classes and the formula map

This module gathers cap products with the tautological first Chern class and the
projective-bundle formula map. The imports include the degree identity that puts each
flat pullback followed by a power of the cap product in the same target Chow group.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

namespace AlgebraicGeometry.ChowGroup

universe u

namespace ChernClassCap

end ChernClassCap

end AlgebraicGeometry.ChowGroup
