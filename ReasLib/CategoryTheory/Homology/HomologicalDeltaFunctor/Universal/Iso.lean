/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Universal.Lift
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Iso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical Isomorphisms of Universal Homological Delta Functors

An isomorphism in degree zero extends canonically to an isomorphism between universal homological
delta functors.
-/

@[expose] public section

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.HomologicalDeltaFunctor.IsUniversal

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

end CategoryTheory.HomologicalDeltaFunctor.IsUniversal
