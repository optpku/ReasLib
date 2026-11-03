/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AmpleCriterion
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 30.17.7: let `X` be a scheme and let `L` be an ample invertible
`𝒪_X`-module. If there is an integer `n₀` such that
`H^p(X, L ^⊗ (-n)) = 0` for every integer `n ≥ n₀` and every `p > 0`, then `X` is
affine. -/

