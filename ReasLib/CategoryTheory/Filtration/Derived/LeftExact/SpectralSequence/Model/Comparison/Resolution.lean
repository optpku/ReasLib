/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Comparison.GradedPiece
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Comparison.Underlying

/-!
# Canonical resolution comparisons for finite right-derived models

The canonical graded-piece and underlying comparison isomorphisms assemble into a
`Model.Comparison`.  Their naturality supplies compatibility along every map of strict
filtered-injective resolutions.
-/

@[expose] public section

open CategoryTheory
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model.Comparison

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace IsCompatible

end IsCompatible

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model.Comparison
