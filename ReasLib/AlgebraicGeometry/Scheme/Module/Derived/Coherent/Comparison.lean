/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison.Noetherian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison.Minus

/-!
# Background for comparing coherent derived categories

This module collects the category of coherent sheaves, closure properties
of coherent sheaves on ringed sites, and derived quasi-coherent comparison
on Noetherian schemes. It also re-exports the bounded and bounded-above
comparison machinery for derived categories with cohomology in a specified
subcategory.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u w

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsNoetherian X]
variable [HasDerivedCategory.{w} (SheafOfModules X.ringCatSheaf)]

end AlgebraicGeometry.Scheme
