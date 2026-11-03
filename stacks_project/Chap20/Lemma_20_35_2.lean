/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.IdealPower.MittagLeffler
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 20.35.2

The topological-space presentation is a specialization of the site-level two-parameter
ideal-power API.  The canonical `Family` packages the compatible squares and short exact rows;
the `Eventual` namespace packages the stable ranges and the graded action.  No Chapter 21 import
is needed here.
-/

/- Lemma 20.35.2: the stable ideal-power cohomology criterion implies Mittag-Leffler for the
cohomology tower. -/

#check @CategoryTheory.PNatInverseSystem.IdealPower.Family
#check @CategoryTheory.PNatInverseSystem.IdealPower.Family.row

