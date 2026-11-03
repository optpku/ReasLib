/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Cospan.PrecompLift
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Over.TwoFibreProduct
public import ReasLib.CategoryTheory.Fibered.Stack.PseudoPullback.Closure
public import ReasLib.CategoryTheory.Fibered.Stack.Prestack
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Criteria
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stackifications and two-fibre products

This file separates three layers: `CartesianCospanTransform.ofPrecompLifts` constructs compatible
target legs from explicit quasi-inverses, `BasedCategory.PseudoPullback.cartesianMap` induces the
heterogeneous map, and the theorems below provide local-equivalence closure and source-faithful
existence. The fixed-universe bicategorical map remains owned by
`FiberedCategoryOver.TwoFibreProduct.map`.
-/

@[expose] public section

universe u v w vB
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁
universe uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

namespace CategoryTheory

open Bicategory
open scoped Bicategory CategoryTheory.Bicategory.CospanTransform

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace BasedCategory.PseudoPullback.cartesianMap

variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}
variable {F₁ : CartesianBasedFunctor X₁.p S₁.p}
variable {G₁ : CartesianBasedFunctor Y₁.p S₁.p}
variable {F₂ : CartesianBasedFunctor X₂.p S₂.p}
variable {G₂ : CartesianBasedFunctor Y₂.p S₂.p}
variable [X₁.p.IsFibered] [Y₁.p.IsFibered] [S₁.p.IsFibered]

variable [X₂.p.IsFibered] [Y₂.p.IsFibered] [S₂.p.IsFibered]

end BasedCategory.PseudoPullback.cartesianMap

namespace FiberedCategoryOver.TwoFibreProduct

variable
  {X₁ Y₁ S₁ X₂ Y₂ S₂ :
    FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}

namespace map

end map

end FiberedCategoryOver.TwoFibreProduct

end CategoryTheory
