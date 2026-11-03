/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Universal.Desc
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Iso
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Canonical Isomorphisms of Universal Delta Functors

An isomorphism in degree zero extends canonically to an isomorphism between
universal cohomological delta functors.
-/

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.IsUniversal

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

end CategoryTheory.CohomologicalDeltaFunctor.IsUniversal
