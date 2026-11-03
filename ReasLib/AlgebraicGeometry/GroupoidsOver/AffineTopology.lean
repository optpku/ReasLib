/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Affine
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Affine

/-!
# Associated affine sites of a category fibred in groupoids

A category fibred in groupoids over `(Sch/S)_fppf` inherits a Grothendieck
topology on `𝒳_affine` from each of the five standard sites `(Aff/S)_τ`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u w

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
