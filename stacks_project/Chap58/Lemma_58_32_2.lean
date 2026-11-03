/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.FiniteEtale
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 58.32.2: an étale morphism from an affine scheme to affine `n`-space over a
positive-characteristic field can be replaced by a finite étale morphism inducing the same
structure morphism to `Spec k`. -/

