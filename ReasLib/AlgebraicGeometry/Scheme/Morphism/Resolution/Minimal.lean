/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution

/-!
# Minimal resolutions of schemes

For a resolution of a Noetherian integral scheme, `IsMinimalResolution`
requires every other resolution of the same target to admit a factorization
through it over that target.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A resolution is minimal when every resolution over the same integral Noetherian target factors
through it. -/
def IsMinimalResolution {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsNoetherian Y] [IsIntegral Y] [IsResolution f] : Prop :=
  ∀ (Z : Scheme.{u}) (g : Z ⟶ Y) [IsResolution g],
    ∃ u : Z ⟶ X, u ≫ f = g

end AlgebraicGeometry
