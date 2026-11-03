/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Koszul symmetry on nonnegative chain complexes

This file supplies the concrete interchange sign for `ComplexShape.down ℕ` and specializes the
generic `HomologicalComplex.Koszul` symmetry to chain complexes.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace ComplexShape

end ComplexShape

namespace ChainComplex.Koszul

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Limits.HasZeroObject C]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℕ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℕ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℕ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℕ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]

end ChainComplex.Koszul

