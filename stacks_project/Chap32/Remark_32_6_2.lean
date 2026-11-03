/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation.Yoneda
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

/- A set-valued presheaf on `(Over S)ᵒᵖ` preserves directed affine inverse
limits when its induced cocone on values is a colimit. -/
#check
  (AlgebraicGeometry.Scheme.Over.PreservesDirectedAffineLimits :
    ∀ (S : AlgebraicGeometry.Scheme.{u}), ((Over S)ᵒᵖ ⥤ Type v) → Prop)

/- Remark 32.6.2: the functor of points of `f : X ⟶ S`
preserves directed affine limits exactly when `f` is locally of finite
presentation. -/

