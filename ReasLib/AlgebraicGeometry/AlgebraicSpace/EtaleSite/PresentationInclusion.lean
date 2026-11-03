/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-! # The small-etale presentation inclusion into algebraic spaces

The actual chart conversion keeps the source presentation site distinct from the native
Yoneda site and then includes its scheme charts as algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
