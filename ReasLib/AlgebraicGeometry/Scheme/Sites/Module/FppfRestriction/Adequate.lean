/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.FppfRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.FppfRestriction.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace SheafOfModules.IsAdequate

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules.IsAdequate
