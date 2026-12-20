/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The subobject represented by a monomorphic skeleton counit

This file isolates the category-generic comparison between a chosen simplicial skeleton and the
subobject represented by its counit. The only substantive input is that the counit is monomorphic;
no additive or abelian structure is needed.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Skeleton.counit

variable {A : Type u} [Category.{v} A]

/-- The canonical isomorphism from a simplicial skeleton to the object underlying the subobject
represented by its monomorphic counit. -/
@[stacks 018U "skeleton as the subobject represented by a monomorphic counit"]
noncomputable def subobjectIso (n : ℕ)
    [SimplicialObject.Truncated.HasSkeletons A n]
    (U : SimplicialObject A) [Mono ((skAdj n).counit.app U)] :
    (sk n).obj U ≅
      (Subobject.mk ((skAdj n).counit.app U) : SimplicialObject A) :=
  (Subobject.underlyingIso ((skAdj n).counit.app U)).symm

namespace subobjectIso

end subobjectIso

end CategoryTheory.SimplicialObject.Skeleton.counit
