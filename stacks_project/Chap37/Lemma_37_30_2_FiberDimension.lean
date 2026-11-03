/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.Target

/-!
# Target-indexed dimensions of fibres

This compatibility module re-exports and checks the shared target-indexed
fibre-dimension API.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

#check (AlgebraicGeometry.Scheme.Hom.fiberDimension :
  ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Y → WithBot ℕ∞)

end AlgebraicGeometry.Scheme.Hom
