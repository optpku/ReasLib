/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Functor

/-!
# Tensor comparison on homotopy categories of cochain complexes

This file specializes the generic two-variable localization API to the canonical tensor
comparison for a termwise monoidal additive functor on unbounded cochain complexes.  The generic
localization layer remains independent of totalization and coproduct-preservation hypotheses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy.Cochain

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C] [SymmetricCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
variable (F : C ⥤ D) [F.Additive] [F.Monoidal]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [∀ G₁ G₂ : GradedObject ℤ D, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ D,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ D,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ D,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [Functor.Cochain.HasMappedTensorTotals F]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [HomotopyCategory.Koszul.TensorDescends (C := D)]

/-- The canonical cochain-complex unit isomorphism descended to homotopy categories. -/
@[stacks 07A4 "canonical homotopy-category unit isomorphism"]
noncomputable def unitIso :
    𝟙_ (HomotopyCategory D (up ℤ)) ≅
      (F.mapHomotopyCategory (up ℤ)).obj
        (𝟙_ (HomotopyCategory C (up ℤ))) :=
  Homotopy.unitIsoOfComp F (Functor.Cochain.unitIso F)

namespace TensorComparison

end TensorComparison

section Strong

end Strong

end CategoryTheory.Functor.Homotopy.Cochain
