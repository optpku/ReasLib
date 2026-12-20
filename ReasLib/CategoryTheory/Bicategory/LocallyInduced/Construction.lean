/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.HomProperty
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Locally induced bicategories

This file constructs the bicategory obtained by retaining selected `1`-morphisms of an ambient
bicategory while keeping all ambient `2`-morphisms between them. It owns the basic constructors,
the bicategory instance, and computation lemmas for ambient representatives.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u' w' v' u''

namespace Bicategory

variable {B : Type u'}

/-- `LocallyInducedBicategory C F Q` equips the object type `B` with the bicategory whose
`1`-morphisms are the ambient `1`-morphisms satisfying `Q`, and whose `2`-morphisms are all
ambient `2`-morphisms between them.

It is the two-dimensional analogue of `InducedWideCategory`: `F` chooses the ambient objects,
`Q` chooses the `1`-morphisms, and local fullness avoids imposing a redundant property on
`2`-morphisms.

This is deliberately a typeclass synonym, following mathlib's
`Bicategory.InducedBicategory`: the object labels remain definitionally equal to `B`, while the
parameters distinguish the selected hom categories and hence the bicategory instance. Replacing
it by a one-field structure would add an uninformative object projection at every use. -/
@[stacks 0040 "locally induced bicategory", nolint unusedArguments]
def LocallyInducedBicategory
    (C : Type u) [Bicategory.{w, v} C]
    (F : B → C) (Q : HomProperty F) [Q.IsMultiplicative] :=
  B

namespace LocallyInducedBicategory

variable {C : Type u} [Bicategory.{w, v} C] {F : B → C}
  {Q : HomProperty F} [Q.IsMultiplicative]

/-- Coerce an object of a locally induced bicategory through its ambient
object family, as for mathlib's `InducedBicategory`. -/
instance hasCoeToSort {α : Sort*} [CoeSort C α] :
    CoeSort (LocallyInducedBicategory C F Q) α :=
  ⟨fun X ↦ F X⟩

/- Proof strategy: the object projection of the subtype constructor is definitionally `f`. -/

section Construction

/- Proof strategy: unfold `categoryStruct`; the identity is the selected ambient identity by
definition. -/

/- Proof strategy: unfold `categoryStruct`; the composite is the selected ambient composite by
definition. -/

/- Proof strategy: unfold the full-subcategory hom category; its identity cell is the ambient
identity cell. -/

/- Proof strategy: unfold the full-subcategory hom category; vertical composition is inherited
from the ambient hom-category. -/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: apply `ObjectProperty.hom_ext`; the ambient equation is
`CategoryTheory.Bicategory.whiskerLeft_id f.obj g.obj`. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; use the ambient
`CategoryTheory.Bicategory.whiskerLeft_comp` law. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; expose the ambient cells and apply
`CategoryTheory.Bicategory.id_whiskerLeft η.hom`. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; the resulting ambient equation is
`CategoryTheory.Bicategory.comp_whiskerLeft f.obj g.obj η.hom`. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; use the ambient
`CategoryTheory.Bicategory.id_whiskerRight f.obj g.obj` law. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; expose the ambient cells and apply
`CategoryTheory.Bicategory.whiskerRight_id η.hom`. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; the underlying equation is the ambient
`CategoryTheory.Bicategory.whiskerRight_comp η.hom h.obj k.obj` law. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; use the ambient
`CategoryTheory.Bicategory.comp_whiskerRight η.hom θ.hom k.obj` law. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; use the ambient
`CategoryTheory.Bicategory.whisker_assoc f.obj η.hom k.obj` law. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; the remaining equality is the ambient
`CategoryTheory.Bicategory.whisker_exchange η.hom θ.hom`. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; the ambient representatives satisfy
`CategoryTheory.Bicategory.pentagon f.obj g.obj h.obj k.obj`. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; use the ambient
`CategoryTheory.Bicategory.triangle f.obj g.obj` law. -/

end Implementation

end Construction

/- Proof strategy: unfold the bicategory instance and `Implementation.whiskerLeft`. -/

/- Proof strategy: unfold the bicategory instance and `Implementation.whiskerRight`. -/

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
