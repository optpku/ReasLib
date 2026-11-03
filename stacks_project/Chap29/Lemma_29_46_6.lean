/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Subring

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.46.6: if `A ⊂ B` is a ring extension such that `Spec(B) → Spec(A)` is a universal
homeomorphism and `A ≠ B`, then either some `b ∈ B \ A` has `b ^ 2 ∈ A` and `b ^ 3 ∈ A`, or for
some prime number `p` some `b ∈ B \ A` has `p * b ∈ A` and `b ^ p ∈ A`. -/

