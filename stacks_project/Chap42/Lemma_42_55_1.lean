/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.Situation_42_7_1
public import stacks_project.Chap42.Remark_42_35_5_Completion
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExteriorPower.ChernProduct
import Mathlib.Algebra.Ring.Subring.Basic
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

section

variable {S X : Scheme.{u}} (p : X ⟶ S)
variable [UniversallyCatenary S] [LocallyOfFiniteType p]
variable (δ : S → ℤ) [IsDimensionFunction δ]
variable (E : X.Modules) (r : ℕ) [E.IsFiniteLocallyFreeOfRank r] (hr : 0 < r)

/- Lemma 42.55.1: for a positive-rank finite locally free module `E`, the alternating
product of the total Chern classes of `Λ[n] E` is `1` through degree `r - 1`, and its
degree-`r` term is `-((r - 1)! * c_r(E))`. Equality after `PowerSeries.trunc (r + 1)`
expresses the omitted terms of degree greater than `r`. -/

end
