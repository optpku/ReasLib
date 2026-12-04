/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafComposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard

/-!
# Universe lifts and Picard groups of algebraic spaces

This module re-exports the Picard group theory of sheaves of modules, including
the algebraic-space setting on the small étale ringed site. It also collects
the imports for universe lifts of module sections and sheaf composition on that
site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf CategoryTheory.Functor
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open CategoryTheory.Abelian

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules

namespace AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening
