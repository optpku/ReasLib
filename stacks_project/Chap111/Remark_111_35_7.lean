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

/- Remark 111.35.7: Exercise 111.35.6 explains why the tangent space of a
scheme `X` must be taken relative to a base `S` to get a good notion. For
`X = AffineSpaceOverField k 1`, `tangentDimensionAt (affineSpaceOverFieldHom k 1) x`
stays `1`, while `Module.rank (tangentSpaceAt (terminal.from X) x)` is strictly
larger whenever the extra Kähler rank `Module.rank (Ω[k⁄ℤ] →ₗ[k] κ(x))` is
nonzero. -/

end AlgebraicGeometry
