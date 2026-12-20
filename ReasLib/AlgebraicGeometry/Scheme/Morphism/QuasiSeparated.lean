/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineOpenPair

/-!
# Reusable criteria for quasi-separated scheme morphisms
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry

namespace Scheme.AffineOpenCover

/-- An affine open cover has compact intersections when every two chart images have compact
intersection in the ambient scheme. -/
@[stacks 01KO "affine cover with compact intersections"]
def HasCompactIntersections {X : Scheme.{u}} (𝒱 : X.AffineOpenCover.{v}) : Prop :=
  ∀ i j : 𝒱.I₀,
    IsCompact ((𝒱.f i).opensRange ∩ (𝒱.f j).opensRange : Set X)

end Scheme.AffineOpenCover

end AlgebraicGeometry
