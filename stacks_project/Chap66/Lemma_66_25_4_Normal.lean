/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normal

@[expose] public section

universe u

/-! Compatibility checks for the normal algebraic-space API. -/
#check (AlgebraicGeometry.AlgebraicSpace.IsNormal :
  ∀ {S : AlgebraicGeometry.Scheme.{u}},
    AlgebraicGeometry.AlgebraicSpace S → Prop)

