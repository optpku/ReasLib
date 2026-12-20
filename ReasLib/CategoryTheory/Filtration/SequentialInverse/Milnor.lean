/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Filtration.SequentialInverse
public import ReasLib.CategoryTheory.InverseSystem.Milnor

@[expose] public section

/-!
# Milnor Product Sequences of Sequential Inverse Filtrations

This leaf adds the product-level Milnor sequence to the basic chosen-limit
presentation.  Keeping it separate lets clients which only manipulate a
tower, its cone, and its limit comparison avoid product assumptions.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace SequentialInverseFiltration

namespace Milnor

section

variable [Preadditive C] [HasCountableProducts C]

/-- The canonical map from the categorical limit of a sequential inverse filtration to the
product of its quotient stages. -/
noncomputable abbrev limitToProduct {I : C} {admissibleEpi : MorphismProperty C}
    {pieceProperty : C → Prop}
    (F : SequentialInverseFiltration I admissibleEpi pieceProperty) :
    limit F.tower ⟶ ∏ᶜ F.tower.family :=
  Pi.lift fun n ↦ limit.π F.tower (op n)

/-- The canonical map from the object presented by a sequential inverse filtration to the product
of its quotient stages. -/
noncomputable abbrev comparison {I : C} {admissibleEpi : MorphismProperty C}
    {pieceProperty : C → Prop} (F : SequentialInverseFiltration I admissibleEpi pieceProperty) :
    I ⟶ ∏ᶜ F.tower.family :=
  F.limitComparison.hom ≫ limitToProduct F

end

section

variable [Abelian C] [HasCountableProducts C]

end

end Milnor

end SequentialInverseFiltration

end CategoryTheory
