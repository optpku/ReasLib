/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Map.Displayed
public import ReasLib.CategoryTheory.DisplayedCategory.Total.Transport

/-!
# The Total Category of Grothendieck Spectral-Sequence Realizations

Grothendieck spectral-sequence realizations form the total category of their displayed family
over the bounded-below derived category.  This file keeps the Grothendieck names for the
realization and map components while reusing the generic displayed-total category, its base
projection, and its equality transport.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB wC v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Grothendieck.SpectralSequence

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C] [HasInjectiveResolutions B]

namespace Total

variable {G : B ⥤ C} [G.Additive]
variable {RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
variable {RGF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C}

namespace Hom

end Hom

namespace Hom

end Hom

end Total

end CategoryTheory.Functor.RightDerived.Grothendieck.SpectralSequence
