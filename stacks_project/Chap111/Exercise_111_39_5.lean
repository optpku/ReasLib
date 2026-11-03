/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface.CoordinateProjection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

universe u

namespace AlgebraicGeometry.ProjectiveSpace.Hypersurface

/- Exercise 111.39.5: a hypersurface in projective 3-space defined by
`F = X₀G + X₁H`, with homogeneous `G`, `H` of positive degree and no common
projective zero of `X₀`, `X₁`, `G`, `H`, admits a nonconstant morphism over
`Spec k` to projective 1-space. On field-valued points it sends
`(x₀ : x₁ : x₂ : x₃)` to `(x₀ : x₁)` whenever the first two coordinates are
not both zero. -/

end AlgebraicGeometry.ProjectiveSpace.Hypersurface
