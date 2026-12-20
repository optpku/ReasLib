/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Model
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Source
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.Resolution
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-right derived tensor models from K-flat resolutions

This leaf is the canonical bridge from a selected functorial K-flat resolution to the ambient
derived tensor product.  It supplies concrete counit components; the left-derived universal
property is a named proposition and is not inferred from monoidality alone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right.KFlat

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

variable [DerivedCategory.KFlat.IsLocalization (C := C)]

/-- Stacks 0FPB: the homotopy representative used for a derived object. -/
@[stacks 0FPB "K-flat bridge representative"]
noncomputable abbrev representative (E : DerivedCategory C) :
    HomotopyCategory C (up ℤ) :=
  (HomotopyCategory.quotient C (up ℤ)).obj
    ((DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objPreimage E)

/-- Stacks 0FPB: compare a derived object with the localization of its selected K-flat
representative. -/
@[stacks 0FPB "K-flat representative comparison"]
noncomputable def representativeIso
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C) :
  E ≅ (DerivedCategory.KFlat.resolvedLocalization P).obj (representative E) :=
  (DerivedTensor.Right.representativeIso E).symm ≪≫
    (DerivedCategory.KFlat.resolutionObjIso P (representative E)).symm

end CategoryTheory.DerivedCategory.DerivedTensor.Right.KFlat
