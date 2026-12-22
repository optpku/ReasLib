/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site

/-!
# The free locus of a scheme module

For a sheaf of modules on a scheme, `AlgebraicGeometry.Scheme.Modules.freeLocus`
is the open consisting of points with an open neighborhood on which the
restricted sheaf is free. It is defined as the supremum of all opens on which
that restriction is free.
-/

@[expose] public section
open TopologicalSpace
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Modules
/-- The union of the open subsets on which a scheme module is free. -/
def freeLocus {X : Scheme.{u}} (F : X.Modules) : X.Opens :=
  sSup {U : X.Opens | SheafOfModules.IsFree (F.over U)}

end AlgebraicGeometry.Scheme.Modules
