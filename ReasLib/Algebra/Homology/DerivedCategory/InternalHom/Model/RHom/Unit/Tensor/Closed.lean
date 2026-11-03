/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Unit.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.RHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bundled regular-object tensor-unit comparisons

This leaf specializes the regular-object fixed-left tensor comparisons to the tensor model stored
in an explicit `RHom.ClosedComparison`.  The ambient unit identification remains an input.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

section Bifunctor

variable [∀ G₁ G₂ : GradedObject ℤ (ModuleCat.{u} A), GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} A),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} A),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (ModuleCat.{u} A),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := ModuleCat.{u} A)]

variable [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} A)]

end Bifunctor

end CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison
