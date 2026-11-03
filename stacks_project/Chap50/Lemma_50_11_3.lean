/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HodgeChern
import ReasLib.AlgebraicGeometry.ProjectiveSpace.DifferentialFormCohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 50.11.3 (1): on standard projective `n`-space over `A`, the cohomology of
the sheaf of relative `p`-forms vanishes unless `p = q` and `q ≤ n`. -/

/- Lemma 50.11.3 (2): for `p ≤ n`, the `p`th cohomology of relative `p`-forms on
standard projective `n`-space over `A` is free of rank one. -/

/- Lemma 50.11.3: for `0 ≤ p ≤ n`, the distinguished basis vector of
`H^p(ℙⁿ_A, Ω^p)` is the cohomology class of the logarithmic Čech cocycle
`c₁^Hodge(𝒪(1))^p`. -/

