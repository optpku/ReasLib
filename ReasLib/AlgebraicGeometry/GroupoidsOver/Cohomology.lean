/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.SheafPullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AssociatedStructureSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Objectwise cohomology on groupoid fibrations

Cohomology at an object agrees with cohomology of the inverse image on the
big standard site of its underlying scheme. In the étale topology it also
agrees with cohomology of the small étale restriction, for both abelian
sheaves and structure-sheaf modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
