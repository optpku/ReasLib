/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental
public import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Chern classes from the projective-bundle formula

This file packages the degree-specific projective-bundle formula and uses its additive
equivalence to construct the normalized Chern classes in relative Chow groups.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ChowGroup

namespace ProjectiveBundleFormula

end ProjectiveBundleFormula

namespace ProjectiveBundle.Formula

end ProjectiveBundle.Formula

namespace ProjectiveBundle

end ProjectiveBundle

end ChowGroup

end AlgebraicGeometry
