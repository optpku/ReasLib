/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ConnectedComponents

open CategoryTheory CategoryTheory.Limits

universe u

#check
  (AlgebraicGeometry.Scheme.Hom.geometricFiberComponentCount :
    ∀ {X Y : AlgebraicGeometry.Scheme.{u}}, (X ⟶ Y) → Y → ℕ∞)

