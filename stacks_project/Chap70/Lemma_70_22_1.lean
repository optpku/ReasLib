/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.ValuativeCriterion.DVR
import StacksCheckRecall

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 70.22.1: A separated finite-type morphism to a locally Noetherian
algebraic space is proper if DVR valuative squares factoring generically through
a dense finite-type morphism admit lifts over the original DVR. -/

