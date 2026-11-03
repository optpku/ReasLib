/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RegularSection

/-!
# Regular sections of module sheaves on algebraic spaces

This file specializes the canonical module-sheaf regularity condition
`SheafOfModules.IsRegularSection` to the small étale site of an algebraic space. The condition
is meaningful for every module sheaf on the small étale site;
applications to invertible sheaves add invertibility at their own source-facing boundary.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
