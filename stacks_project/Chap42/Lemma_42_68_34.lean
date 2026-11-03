/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ScalarQuotient.Determinant.ShortExact
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

/- Lemma 42.68.34: the scalar-quotient determinant of the middle term of a short
exact sequence of finite dimension-one modules is the product of those of the
outer terms when both scalars act regularly on all three modules. -/

