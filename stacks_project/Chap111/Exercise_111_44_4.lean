/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Surface.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Exercise 111.44.4: over an algebraically closed field `k`, a projective
surface `X` admits, for every `n : ℕ`, a proper closed subscheme `Z ⊂ X`,
recorded as `Z : X.left.IdealSheafData` with `Z.support ≠ ⊤`, such that
`n < dim_k H¹(Z, 𝒪_Z)`. -/

end AlgebraicGeometry.SchemeOverField
