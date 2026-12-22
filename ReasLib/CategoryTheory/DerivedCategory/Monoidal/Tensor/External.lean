/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
public import ReasLib.CategoryTheory.Monoidal.ExternalProduct.Presheaf
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Heterogeneous derived external tensor

For module-valued presheaves, the product-site tensor is obtained by exact pullback along the two
projections followed by the canonical two-variable derived tensor on the product presheaf
category.  The construction is a genuine bifunctor.  Its underived model is the naturally
isomorphic projection-pullback presentation
`CategoryTheory.MonoidalCategory.ExternalProduct.tensorPullback`.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe q₁ q₂ q₁₂ u₁ v₁ u₂ v₂ w

namespace CategoryTheory.DerivedCategory.DerivedTensor.External

variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {B : Type w} [CommRing B]
variable [HasDerivedCategory.{q₁} (ModuleCat.Presheaf C₁ B)]
variable [HasDerivedCategory.{q₂} (ModuleCat.Presheaf C₂ B)]
variable [HasDerivedCategory.{q₁₂} (ModuleCat.Presheaf (C₁ × C₂) B)]

/-- Exact inverse image along the first projection on derived presheaves. -/
@[stacks 08QB "derived first projection inverse image"]
noncomputable abbrev leftDerived :
    DerivedCategory (ModuleCat.Presheaf C₁ B) ⥤
      DerivedCategory (ModuleCat.Presheaf (C₁ × C₂) B) :=
  (MonoidalCategory.ExternalProduct.left
    (C₁ := C₁) (C₂ := C₂) (A := ModuleCat B)).mapDerivedCategory

/-- Exact inverse image along the second projection on derived presheaves. -/
@[stacks 08QB "derived second projection inverse image"]
noncomputable abbrev rightDerived :
    DerivedCategory (ModuleCat.Presheaf C₂ B) ⥤
      DerivedCategory (ModuleCat.Presheaf (C₁ × C₂) B) :=
  (MonoidalCategory.ExternalProduct.right
    (C₁ := C₁) (C₂ := C₂) (A := ModuleCat B)).mapDerivedCategory

/-- Simultaneous derived inverse image along the two projections. -/
@[stacks 08QB "product of the derived projection inverse images"]
noncomputable abbrev pullback :
    (DerivedCategory (ModuleCat.Presheaf C₁ B) ×
      DerivedCategory (ModuleCat.Presheaf C₂ B)) ⥤
        DerivedCategory (ModuleCat.Presheaf (C₁ × C₂) B) ×
          DerivedCategory (ModuleCat.Presheaf (C₁ × C₂) B) :=
  (leftDerived (C₁ := C₁) (C₂ := C₂) (B := B)).prod
    (rightDerived (C₁ := C₁) (C₂ := C₂) (B := B))

end CategoryTheory.DerivedCategory.DerivedTensor.External
