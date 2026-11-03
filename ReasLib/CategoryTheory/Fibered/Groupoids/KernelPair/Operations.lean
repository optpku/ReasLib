/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Lift
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Lift
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-! # Literal kernel-pair triple operations

The operations in this leaf retain the explicit based pseudo-pullback carriers and
their supplied component maps.  They do not select a map from a bilimit existence
certificate.  The bicategorical law fields may remain deferred in the chapter facade.
-/

@[expose] public section

open CategoryTheory Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.TwoFibreProduct

noncomputable section

universe u v w

namespace CategoryTheory.FiberedCategoryOver.Groupoids.KernelPair

variable {C : Type u} [Category.{v} C]
variable {X U : FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

end CategoryTheory.FiberedCategoryOver.Groupoids.KernelPair
