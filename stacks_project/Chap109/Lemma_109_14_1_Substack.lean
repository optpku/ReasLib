/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.IsolatedSingularities

/-! # The isolated-singularities condition on families of curves -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

universe u

#check (AlgebraicGeometry.AlgebraicSpace.OpenSubspace.inverseImage :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S},
    OpenSubspace X → (Y ⟶ X) → OpenSubspace Y)

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
