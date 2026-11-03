/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.Algebra.Category.Grp.Presheaf.Derived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of Derived Modules on Ringed Sites

The underlying presheaf of a module sheaf is only left exact, so its action on an arbitrary
derived module is modeled by a total right derived functor.  This file owns that functor and the
resulting cohomology presheaves, separately from the ordinary cohomology sheaves in the module
category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived

-- Local instance justification (defeq pin): generic derived-presheaf and homology APIs must align with the canonical RingedSite.Hom.ModuleDerived presentation.

end RingedSite.Hom.ModuleDerived

namespace RingedSiteCohomology

/- The notation keeps the source-facing formulas short while all owners remain in
`RingedSite.Hom.ModuleDerived`. -/

end RingedSiteCohomology
