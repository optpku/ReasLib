/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.SectionDivisor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.SectionDivisor

/-!
# Divisor and first Chern class of a nonzero section

Both comparisons retain the scheme-theoretic multiplicities of the zero
subspace and the grading by the given dimension function.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 82.17.2: For a good integral algebraic space and a nonzero global
section of an invertible module, the divisor cycle equals the associated
cycle of the zero subspace in degree `dim_δ(X) - 1`. -/

/- The first Chern class capped with the fundamental cycle is the same
zero-subspace cycle's class in the Chow group. -/

