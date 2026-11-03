/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InSets.Hom
public import ReasLib.CategoryTheory.Fibered.Sets.TwoFibreProduct.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pseudofunctor.Computations

/-!
# Action of two-fibre products of categories fibred in sets

This leaf owns direct `1`-cell, `2`-cell, and local Hom actions. Their data are the explicit
based pseudo-pullback actions, lifted only through the locally full induced bicategory.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets.TwoFibreProduct

variable {S T : Bicategory.Cospan
  (FiberedCategoryOver.Sets.{u, v, max w (max u (max v vB)), max v vB} C)}

end FiberedCategoryOver.Sets.TwoFibreProduct

end CategoryTheory
