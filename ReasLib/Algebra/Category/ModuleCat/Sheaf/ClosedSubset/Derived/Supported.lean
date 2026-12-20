/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ClosedSubset.Derived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Support
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Coreflective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived module sheaves supported on a closed subset

For a sheaf of rings `𝒪` and a bundled closed subset `Z`, derived direct image identifies the
derived category on `Z` with the full subcategory of ambient derived modules whose cohomology is
supported on `Z`.  The resulting inclusion is coreflective, with coreflector obtained from derived
sections with support followed by the lifted direct image.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.ClosedSubset

variable {X : TopCat.{u}} (𝒪 : X.Sheaf RingCat.{u}) (Z : Closeds X)
variable [HasDerivedCategory (SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪))]
variable [HasDerivedCategory (SheafOfModules.{u} (OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)))]

/-- The full subcategory of ambient derived modules whose cohomology is supported on `Z`. -/
@[stacks 0AEF "derived modules supported on a closed subset"]
abbrev SupportedDerived :=
  DerivedCategory.CohomologyIn
    (SheafOfModules.supportedOn (𝒪 := OpenSubset.Restriction.onSite 𝒪) (Z : Set X))

namespace SupportedDerived

/-- The inclusion of derived modules supported on `Z` into the ambient derived category. -/
@[stacks 0AEF "inclusion of supported derived modules"]
abbrev inclusion :
    SupportedDerived 𝒪 Z ⥤
      DerivedCategory (SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪)) :=
  (DerivedCategory.cohomologyIn
    (SheafOfModules.supportedOn (𝒪 := OpenSubset.Restriction.onSite 𝒪) (Z : Set X))).ι

end SupportedDerived

namespace Derived.Pushforward

end Derived.Pushforward

namespace SupportedDerived

end SupportedDerived

end SheafOfModules.ClosedSubset
