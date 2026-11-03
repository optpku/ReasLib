/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative
import StacksCheckRecall

universe u

open scoped TensorProduct

/- Definition 47.27.1: for a flat finitely presented commutative algebra `A` over `R`,
a relative dualizing complex is an `R`-perfect object `K` of `D(A)` whose derived Hom over
`A ⊗[R] A` from the diagonal copy of `A` to the base change of `K` is isomorphic to `A`. -/

