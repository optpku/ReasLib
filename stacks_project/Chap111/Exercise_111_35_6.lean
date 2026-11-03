/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.AffineLine
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

/- Exercise 111.35.6 (1): for a closed point `x` of `AffineSpaceOverField k 1`,
the relative tangent dimension of `affineSpaceOverFieldHom k 1` at `x` is `1`. -/

/- Exercise 111.35.6 (2): at the generic point of `AffineSpaceOverField k 1`,
the relative tangent dimension of `affineSpaceOverFieldHom k 1` is `1`. -/

/- Exercise 111.35.6 (3): for a closed point `x` of `AffineSpaceOverField k 1`,
viewed over `Spec ℤ` via `terminal.from`, the `κ(x)`-rank of
`tangentSpaceAt (terminal.from X) x` equals
`1 + Module.rank (Ω[k⁄ℤ] →ₗ[k] κ(x))`. -/

/- Exercise 111.35.6 (4): at the generic point of `AffineSpaceOverField k 1`,
viewed over `Spec ℤ` via `terminal.from`, the `κ(η)`-rank of
`tangentSpaceAt (terminal.from X) η` equals
`1 + Module.rank (Ω[k⁄ℤ] →ₗ[k] κ(η))`. -/

end AlgebraicGeometry
