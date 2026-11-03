/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Cohomology.Vanishing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.22.6: let `X` be a proper, reduced, connected, one-dimensional scheme
over a field, let `L` be an invertible module on `X`, and let `Z` be a zero-dimensional
closed subscheme. If `H¹(X, Z.toModule ⊗ L)` is nonzero, then some reduced, connected,
one-dimensional closed subscheme `Y` satisfies
`deg(L|_Y) ≤ -2 * χ(Y, 𝒪_Y) + deg(Z ∩ Y)`, where `Z ∩ Y` is the
scheme-theoretic intersection cut out by `Z ⊔ Y`. -/

end AlgebraicGeometry.SchemeOverField
