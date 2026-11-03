/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.GroupTheory.Submonoid.Center
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Basic

/-!
# Cutoff families `A⁽ᵖ⁾(Z ⟶ X)`

Nonnegative completed cutoff families, with the valid fixed-cutoff `p = 1`
Cauchy convolution. General sum-cutoff products live in `Cutoff.SumProduct`.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Cutoff

namespace Family

end Family

end AlgebraicGeometry.BivariantClass.Cutoff
