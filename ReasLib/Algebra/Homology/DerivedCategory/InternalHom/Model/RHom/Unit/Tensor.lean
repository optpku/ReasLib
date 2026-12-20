/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Unit
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor.Unit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor-unit comparisons for the regular derived module

@stack 0E1U

This is the standard-universe ModuleCat specialization of the generic fixed-left derived tensor
unit comparison.  It keeps the ambient tensor model and the identification `A[0] ≅ 𝟙_`
explicit.  The existing `single0DerivedTensorIso` fixes `A[0]` on the right; declarations in this
file fix it on the left.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.Unit

variable {A : Type u} [CommRing A]

/-- `0E1U:` Pair the regular degree-zero object with a varying second tensor factor. -/
@[stacks 0E1U "regular degree-zero fixed-left pair functor"]
noncomputable abbrev singlePair :
    DerivedCategory (ModuleCat.{u} A) ⥤
      DerivedCategory (ModuleCat.{u} A) × DerivedCategory (ModuleCat.{u} A) :=
  DerivedTensor.Bifunctor.Monoidal.Unit.pair (single (A := A))

section Tensor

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

end Tensor

end CategoryTheory.DerivedCategory.InternalHom.RHom.Unit
