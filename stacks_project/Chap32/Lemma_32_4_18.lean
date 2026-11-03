/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 32.4.18: for a directed inverse system of quasi-compact and quasi-separated schemes
over a quasi-compact and quasi-separated base, with affine transition morphisms and affine
limit-to-base morphism, the stage-to-base morphisms are affine at every sufficiently late stage. -/

