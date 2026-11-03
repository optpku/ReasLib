/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.ChernClass
public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Divisor

/-!
# Rank-one Chern classes from the projective-bundle formula

This file compares the degree-one class supplied by geometric projective-bundle-formula data
with the divisor class of a nonzero meromorphic section.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundleFormula

open Scheme.Modules.MeromorphicSection

end AlgebraicGeometry.ChowGroup.ProjectiveBundleFormula
