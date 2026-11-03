/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison

/-! # Restriction from represented groupoid fibrations to small étale sites -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
