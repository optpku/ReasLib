/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.MinimalModel

/-!
# The projective line and minimal models

This module re-exports the projective line over a commutative ring, including its
standard affine charts and structure morphism. It also re-exports the scheme-theoretic
background for minimal models of curves over discrete valuation rings, including
regular schemes and exceptional curves of the first kind.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProjectiveLine

end AlgebraicGeometry.ProjectiveLine
