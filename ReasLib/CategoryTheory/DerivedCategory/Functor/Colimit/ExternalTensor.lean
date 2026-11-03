/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Point
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.External
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Model
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived colimit of an external tensor

This is the reusable module-presheaf form of the product-site lower-shriek comparison.  The
product tensor is the heterogeneous `DerivedTensor.External.obj`; the target tensor uses the
canonical derived tensor on `ModuleCat B`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe q₁ q₂ q₁₂ u₁ v₁ u₂ v₂ w

namespace CategoryTheory.DerivedColimit.ExternalTensor

variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {B : Type w} [CommRing B]

variable [HasColimitsOfShape C₁ᵒᵖ (ModuleCat.{w} B)]
variable [HasColimitsOfShape C₂ᵒᵖ (ModuleCat.{w} B)]
variable [HasColimitsOfShape (C₁ × C₂)ᵒᵖ (ModuleCat.{w} B)]
variable [HasDerivedCategory.{q₁} (ModuleCat.Presheaf C₁ B)]
variable [HasDerivedCategory.{q₂} (ModuleCat.Presheaf C₂ B)]
variable [HasDerivedCategory.{q₁₂} (ModuleCat.Presheaf (C₁ × C₂) B)]

end CategoryTheory.DerivedColimit.ExternalTensor
