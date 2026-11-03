/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.KernelPair.Points
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base

/-!
# Representation of a presheaf kernel pair

Both functors between the literal point presheaf and the explicit pseudo-pullback
are defined on objects and morphisms. The comparison cells use the displayed
base identifications and the two actual presheaf-component maps.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory

noncomputable section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids

end CategoryTheory.FiberedCategoryOver.Groupoids

namespace CategoryTheory.FiberedCategoryOver.Groupoids.PresheafKernelPair

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type v)
variable {X : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}

end CategoryTheory.FiberedCategoryOver.Groupoids.PresheafKernelPair
