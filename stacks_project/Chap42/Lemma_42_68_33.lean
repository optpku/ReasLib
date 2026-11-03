/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.UnitAction
import StacksCheckRecall

@[expose] public section

open scoped nonZeroDivisors

universe u v

/- Lemma 42.68.33 (1): if `u` is a unit and `b` is regular on a finite
dimension-one module `M`, then `d_M(u, b)` is the residue of `u` raised to the
length of `M ⧸ b • ⊤`. -/

/- Lemma 42.68.33 (2): for the self-module `A`, the exponent in the unit formula
for `d_A(u, b)` is the order of vanishing of `b`. -/

