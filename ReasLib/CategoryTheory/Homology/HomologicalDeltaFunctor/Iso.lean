/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor

/-!
# Degreewise isomorphisms of homological delta functors

An isomorphism of homological delta functors evaluates to an isomorphism of ordinary functors in
every degree.  This file is the lower-indexed counterpart of the corresponding cohomological API.
-/

@[expose] public section

noncomputable section

universe vA vB uA uB

namespace CategoryTheory.HomologicalDeltaFunctor.Iso

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]
variable {F G : HomologicalDeltaFunctor A B}

end CategoryTheory.HomologicalDeltaFunctor.Iso
