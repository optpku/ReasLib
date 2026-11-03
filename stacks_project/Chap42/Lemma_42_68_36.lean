/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.MinimalSupport
import StacksCheckRecall

@[expose] public section

open scoped BigOperators

universe u v

/- Lemma 42.68.36: the scalar-quotient determinant of a finite module with
one-dimensional support is the product of the determinants of its minimal-prime quotients,
weighted by the corresponding localized lengths. -/

