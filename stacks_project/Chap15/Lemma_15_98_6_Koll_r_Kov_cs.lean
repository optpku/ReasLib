/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Cohomology

@[expose] public section

/-!
# Lemma 15.98.6 (Kollár-Kovács)

@stack 0EGS
-/

open CategoryTheory

/- Lemma 15.98.6 (Kollár-Kovács) (0EGS): the limit of the cohomology quotient system agrees with
the limit of the cohomology of the ideal-power derived tensor system.  ReasLib exposes the
degreewise theorem with only the preceding Mittag-Leffler hypothesis. -/

