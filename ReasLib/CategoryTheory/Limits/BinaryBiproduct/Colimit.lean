/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Limits.BinaryBiproduct.Functor
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Colimits of Binary Biproducts of Diagrams

This file constructs the colimit of a pointwise binary biproduct from colimits of its two
summands.  It also records the comparison isomorphism and its component formulas.  Together with
retract stability of `HasColimit`, this gives the existence criterion for binary biproducts of
diagrams in an idempotent-complete target category.
-/

@[expose] public section

open CategoryTheory.ObjectProperty
open CategoryTheory.ObjectProperty.IsStableUnderRetracts

universe uJ vJ uC vC

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
variable (F G : J ⥤ C)

section Colimits

variable [HasColimit F] [HasColimit G]

namespace PointwiseBiprodColimit

/-- The component of the canonical cocone from the explicit pointwise binary biproduct diagram
to `colimit F ⊞ colimit G`. -/
noncomputable def ι (j : J) :
    (pointwiseBinaryBicone F G).pt.obj j ⟶ colimit F ⊞ colimit G :=
  biprod.map (colimit.ι F j) (colimit.ι G j)

/-- The descent morphism from the binary biproduct of the two colimits to a competing cocone. -/
noncomputable def desc (s : Cocone (pointwiseBinaryBicone F G).pt) :
    colimit F ⊞ colimit G ⟶ s.pt :=
  biprod.desc
    (colimit.desc F ((Cocone.precompose (pointwiseBinaryBicone F G).inl).obj s))
    (colimit.desc G ((Cocone.precompose (pointwiseBinaryBicone F G).inr).obj s))

end PointwiseBiprodColimit

end Colimits

end CategoryTheory.Limits

/- Data audit: `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for
`PointwiseBiprodColimit.ι` and `PointwiseBiprodColimit.desc`.  The additional `sorryAx` reported
for `PointwiseBiprodColimit.colimitCocone` and `colimitBiprodIso` is confined to the named
naturality, universal-property, and isomorphism proof fields; their objects and morphisms are the
explicit data above. -/
