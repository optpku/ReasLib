/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.Preservation

/-!
# Preservation of directed affine limits on schemes over an algebraic space

The preservation predicate and its diagrammatic characterizations for
set-valued presheaves on schemes over an algebraic space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.SchemeOver

universe u v

#check (AlgebraicGeometry.AlgebraicSpace.SchemeOver.PreservesDirectedAffineLimits :
    ∀ {S : Scheme.{u}} (B : AlgebraicSpace S)
      (F : (SchemeOver B)ᵒᵖ ⥤ Type v), Prop)

