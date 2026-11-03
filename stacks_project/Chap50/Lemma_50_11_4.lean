/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.DeRhamCohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 50.11.4: for `i ≤ n`, the degree-`2 * i` de Rham cohomology of
standard projective `n`-space over `A` has the `i`th de Rham Chern power of `𝒪(1)`
as its singleton basis. -/

/- Lemma 50.11.4: the de Rham cohomology of standard projective `n`-space over
`A` vanishes in every integer degree outside `2 * i` for `i ≤ n`. -/

