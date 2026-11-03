/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.AdicCompletion.PolynomialCounterexample
import StacksCheckRecall

/-!
# Example 15.94.4 (0G3F)

The completed substitution, its cokernel, and the explicit geometric-series class are owned by
`ReasLib.Algebra.Homology.DerivedCategory.Completeness.AdicCompletion.PolynomialCounterexample`.

@stack 0G3F
-/

@[expose] public section

/- Example 15.94.4 (1): the module is the cokernel of completed substitution by `X ↦ p * X`. -/
@[stacks 0G3F "(1), completed-substitution cokernel"]
#check @PadicPolynomialCompletion.substitutionCokernel

/- Example 15.94.4 (2): this cokernel is derived complete. -/

/- Example 15.94.4 (3): the compatible truncations define the concrete geometric series. -/

/- Example 15.94.4 (4): the geometric-series class in the cokernel is nonzero. -/

/- Example 15.94.4 (5): that class lies in every principal-power multiple. -/

/- Example 15.94.4 (6): the cokernel is not ordinarily adically complete. -/

#check @PadicPolynomialCompletion.substitution
#check @PadicPolynomialCompletion.geometricTruncation
#check @PadicPolynomialCompletion.geometricToQuotient

