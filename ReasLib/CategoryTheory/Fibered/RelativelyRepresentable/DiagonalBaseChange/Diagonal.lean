/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Comparison.Map
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Comparison.Target
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal

/-!
# Diagonal target comparison

This leaf identifies the pseudo-pullback comparison target of the generic
fibred diagonal with the ordinary categorical diagonal.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.Diagonal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Proof strategy: unfold `PseudoPullbackComparison.target`, `PseudoPullbackCone.diagonal`, and `Δₚ`;
both functors have identical object and morphism data. -/

namespace Implementation

end Implementation

/- The categorical-pullback target of the generic diagonal cone is explicitly naturally
isomorphic to the ordinary categorical diagonal. -/

namespace Implementation

end Implementation

/- Under the explicit Remark-4.35.8 equivalence, the canonical relative diagonal is the ordinary
categorical-pullback diagonal. The comparison and its inverse use identity components on both
entries of the actual diagonal object. -/

end FiberedCategoryOver.Groupoids.Diagonal

end CategoryTheory
