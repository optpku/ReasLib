/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Category
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Cech
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family

/-!
# Local cohomology on derived-complete objects

Given a functor for local cohomology with support in the zero locus of an ideal
`I`, this module restricts its domain to derived `I`-complete objects by
precomposing with their inclusion in the derived category. Its values lie in
the full subcategory of objects with `I`-power-torsion cohomology.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory
open DerivedCategory.DerivedComplete
open DerivedCategory.DerivedCompletion

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.TorsionComplete

variable {A : Type u} [CommRing A]

/-- Closed-support local cohomology restricted from derived-complete objects to
objects with `I`-power-torsion cohomology. -/
noncomputable def localCohomology (I : Ideal A)
    (RΓZ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I) :
    category I ⥤ IdealPowerTorsion I :=
  (derivedCompleteObjectProperty I).ι ⋙ RΓZ

end CategoryTheory.DerivedCategory.TorsionComplete
