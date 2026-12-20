/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetry of the two-variable derived tensor product

@stack 0BYI

The derived braiding is constructed from the universal property of the canonical total
left-derived bifunctor.  Its two natural transformations are explicit data: only the inverse
laws and their consequences remain proof obligations.  In particular, no auxiliary
left-derived instance for the swapped functor is used to choose either morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]

/-- The product localization commutes with swapping its two inputs. -/
noncomputable def localizationSwapIso :
    localization (C := C) ⋙
        Prod.swap (DerivedCategory C) (DerivedCategory C) ≅
      Prod.swap (HomotopyCategory C (up ℤ)) (HomotopyCategory C (up ℤ)) ⋙
        localization (C := C) :=
  Iso.refl _

/-- The two-variable derived tensor functor with its inputs exchanged. -/
noncomputable abbrev swappedFunctor [Has (C := C)] :
    DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C :=
  Prod.swap (DerivedCategory C) (DerivedCategory C) ⋙ functor (C := C)

end CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor
