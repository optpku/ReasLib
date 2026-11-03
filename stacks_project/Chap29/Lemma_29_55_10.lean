/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.WeakNormalization.Affine

open AlgebraicGeometry
open TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 29.55.10: let `X = Spec(A)` be an affine scheme with finitely many irreducible
components. Then `X` is weakly normal if and only if `A` is seminormal and, for every prime
number `p` and `z, w : A`, if `z` is a nonzerodivisor, `w^p` is divisible by `z^p`, and
`p * w` is divisible by `z`, then `w` is divisible by `z`. -/

