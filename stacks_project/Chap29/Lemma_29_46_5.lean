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

/- Lemma 29.46.5: let `A ⊆ B` be a ring extension such that `Spec(B) → Spec(A)` is a
universal homeomorphism inducing isomorphisms on residue fields. If `A ≠ B`, then there is
some `b ∈ B` with `b ∉ A`, `b ^ 2 ∈ A`, and `b ^ 3 ∈ A`. -/

