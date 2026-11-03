/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Universal Homological Delta Functors

This leaf owns the chosen extension of degree-zero maps.  The choice is hidden behind its
specification and uniqueness lemmas, so clients do not depend on a particular witness.
-/

@[expose] public section

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.HomologicalDeltaFunctor.IsUniversal

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

end CategoryTheory.HomologicalDeltaFunctor.IsUniversal
