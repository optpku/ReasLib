/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.DualizingDegree
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme
open Scheme.DerivedQCoh.ProperDualizingComplex
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.23.4: for a proper one-dimensional scheme `X` over a field with
`H⁰(X, 𝒪_X) = k`, at-worst-nodal singularities, and no rational tail, every
proper reduced connected one-dimensional closed subscheme `Y ≠ X` satisfies
`deg(ω_X|_Y) ≥ dimₖ H¹(Y, 𝒪_Y)`. -/

end AlgebraicGeometry.SchemeOverField
