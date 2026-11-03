/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Dualizing

@[expose] public section

open CategoryTheory
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory
namespace ModuleCat
namespace UpperShriek
namespace Presentation

variable {A B : Type u} [CommRing A] [CommRing B]
  [IsNoetherianRing A] [IsNoetherianRing B]
  [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} A))]
  [BraidedCategory (DerivedCategory (ModuleCat.{u, u} A))]
  [MonoidalCategory (DerivedCategory (ModuleCat.{u, u} B))]
  [BraidedCategory (DerivedCategory (ModuleCat.{u, u} B))]

/- Lemma 47.24.11: for a finite-type homomorphism `φ : A →+* B` of Noetherian rings,
upper shriek on `D[ModuleCat.isFG A]` is naturally isomorphic to duality over `B`
applied after duality over `A` and derived extension of scalars. -/

/- The objectwise form of the functorial comparison. -/

end Presentation
end UpperShriek
end ModuleCat
end CategoryTheory
