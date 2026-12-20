/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.TotalFunctor
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Source comparison for fixed-right derived tensoring

The fixed-right derived tensor owner is defined from a chosen cochain representative and a
homotopy-category totalization.  This file records the canonical comparison with right tensoring
in the monoidal homotopy category.  It is deliberately separate from the derived model owner:
the comparison needs the monoidal localization data, while the model only needs a selected
left-derived universal property.
@stack 064M
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]

/-- The totalized tensor bifunctor valued in the monoidal localization presenting the homotopy
category.  Naming this owner keeps fixed-factor lifting constructions independent of the concrete
presentation of `Localization.Monoidal.toMonoidalCategory`. -/
@[stacks 0G6E "localized tensor bifunctor"]
noncomputable abbrev localizedTensor :
    CochainComplex C ℤ ⥤ CochainComplex C ℤ ⥤
      LocalizedMonoidal (HomotopyCategory.quotient C (up ℤ))
        (HomologicalComplex.homotopyEquivalences C (up ℤ))
        (HomotopyCategory.Koszul.quotientUnitIso (C := C)) :=
  curriedTensor (CochainComplex C ℤ) ⋙
    (Functor.whiskeringRight (CochainComplex C ℤ) (CochainComplex C ℤ)
      (LocalizedMonoidal (HomotopyCategory.quotient C (up ℤ))
        (HomologicalComplex.homotopyEquivalences C (up ℤ))
        (HomotopyCategory.Koszul.quotientUnitIso (C := C)))).obj
      (Localization.Monoidal.toMonoidalCategory
        (HomotopyCategory.quotient C (up ℤ))
        (HomologicalComplex.homotopyEquivalences C (up ℤ))
        (HomotopyCategory.Koszul.quotientUnitIso (C := C)))

/-- The canonical localization lifting datum for right tensoring by a complex.  It is constructed
from the two-variable localized tensor, which keeps the monoidal comparison independent of the
opaque `HomotopyCategory.Koszul.monoidalCategory` instance. -/
@[implicit_reducible, stacks 0G6E "fixed-right tensor lifting"]
noncomputable def rightTensorLifting (P : CochainComplex C ℤ) :
    Localization.Lifting
      (HomotopyCategory.quotient C (up ℤ))
      (HomologicalComplex.homotopyEquivalences C (up ℤ))
      (MonoidalCategory.tensorRight P ⋙
        (HomotopyCategory.quotient C (up ℤ)))
      (MonoidalCategory.tensorRight
        ((HomotopyCategory.quotient C (up ℤ)).obj P)) where
  iso :=
    (Localization.Lifting₂.liftingLift₂Flip
      (localizedTensor (C := C))
      (hF := Localization.Monoidal.isInvertedBy₂
        (HomotopyCategory.quotient C (up ℤ))
        (HomologicalComplex.homotopyEquivalences C (up ℤ))
        (HomotopyCategory.Koszul.quotientUnitIso (C := C)))
      (HomotopyCategory.quotient C (up ℤ))
      (HomotopyCategory.quotient C (up ℤ)) P).iso

end CategoryTheory.DerivedCategory.DerivedTensor.Right
