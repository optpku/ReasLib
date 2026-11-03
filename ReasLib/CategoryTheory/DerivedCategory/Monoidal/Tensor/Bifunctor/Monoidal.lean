/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ambient tensor comparison for the derived tensor bifunctor

@stack 064M

This leaf is the two-variable bridge between the canonical derived tensor bifunctor and an
ambient tensor on the derived category.  A fixed-right model family determines the comparison
components, but not their naturality in the right tensor factor.  The latter is therefore an
explicit proposition consumed by the functor-level API.  No monoidal instance is installed and
no independently chosen tensor functors are identified by definitional equality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Monoidal

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [MonoidalCategory (DerivedCategory C)]

section Canonical

variable [DerivedTensor.Bifunctor.Has (C := C)]

end Canonical

end CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Monoidal
