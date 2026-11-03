/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.DualizingModule

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

/- The dualizing module datum is provided by the normalized dualizing-complex library owner. -/
#check (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.dualizingModule :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (ω : DerivedCategory (ModuleCat.{u} A))
    (hω : ω.IsNormalizedDualizingComplex H), ModuleCat.{u} A)

/- The dimension-specialized computation for the dualizing module is provided by the
normalized dualizing-complex library owner. -/

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end
