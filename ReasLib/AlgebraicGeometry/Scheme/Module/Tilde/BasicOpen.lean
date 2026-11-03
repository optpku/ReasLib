/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Spec.BasicOpen.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Spec.Stalk

/-!
# The tilde sheaf on principal opens and stalks

This file exposes concrete localization equivalences for an affine tilde
module and the compatibility of the principal-open equivalences with
restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.tilde

variable {R : CommRingCat.{u}}

end AlgebraicGeometry.tilde
