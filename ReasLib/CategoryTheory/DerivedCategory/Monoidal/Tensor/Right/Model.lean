/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.Functor.Derived.Model
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit fixed-right derived tensor models

This leaf packages a selected fixed-right left-derived model without choosing a monoidal
structure on the derived category.  The canonical total left-derived functor can therefore be
compared with downstream models through their counits alone.
@stack 064M
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]

/-- The localization used by fixed-right derived tensoring. -/
@[stacks 064M "fixed-right tensor localization"]
abbrev localization :
    HomotopyCategory C (up ℤ) ⥤ DerivedCategory C :=
  DerivedCategory.Qh

/-- The quasi-isomorphisms inverted by fixed-right derived tensoring. -/
@[stacks 064M "fixed-right tensor denominators"]
abbrev qis : MorphismProperty (HomotopyCategory C (up ℤ)) :=
  HomotopyCategory.quasiIso C (up ℤ)

/-- The canonical representative comparison used by every fixed-right derived-tensor model.

This is independent of the chosen tensor model: it only records the standard representative of a
derived object and the comparison from its homotopy localization back to that object. -/
@[stacks 064M "fixed-right representative comparison"]
noncomputable def representativeIso (E : DerivedCategory C) :
    localization.obj
        ((HomotopyCategory.quotient C (up ℤ)).obj
          ((DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objPreimage E)) ≅ E :=
  (DerivedCategory.quotientCompQhIso C).app
      ((DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objPreimage E) ≪≫
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objObjPreimageIso E

end CategoryTheory.DerivedCategory.DerivedTensor.Right
