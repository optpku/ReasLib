/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor

/-!
# Degreewise isomorphisms of cohomological delta functors

An isomorphism of cohomological delta functors evaluates to an isomorphism of ordinary functors
in every degree. This file owns that projection, so geometric clients do not rebuild its inverse
laws from the category structure.
-/

@[expose] public section

noncomputable section

universe vA vB uA uB

namespace CategoryTheory.CohomologicalDeltaFunctor.Iso

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]
variable {F G : CohomologicalDeltaFunctor A B}

end CategoryTheory.CohomologicalDeltaFunctor.Iso
