/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.DifferentialFormCohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 50.11.2 (1): on standard projective `n`-space over `A`, the cohomology of
the sheaf of relative `p`-forms vanishes outside degree `p`, and also when `p > n`. -/

/- Lemma 50.11.2 (2): in degrees `p ≤ n`, the `p`th cohomology of the sheaf of
relative `p`-forms on standard projective `n`-space is a free `A`-module of rank one. -/

/- Lemma 50.11.2 (3): every positive-degree cohomology group of every positive
twist of the sheaf of relative `p`-forms on standard projective `n`-space vanishes. -/

