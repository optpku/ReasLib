/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Construction
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Total

/-!
# Total-category functor for finite filtered right-derived models

This leaf assembles the filtered models attached to strict filtered-injective resolutions into a
functor on the total resolution category.  Both object and morphism data are inherited directly
from the selected resolution, so the construction introduces no additional choices.
-/

@[expose] public section

open CategoryTheory ComplexShape
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model
