/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.ConvergenceCriteria
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

/- Lemma 12.24.13 hypotheses [0BK5]: stage cohomology eventually vanishes above and stabilizes
below. -/
#check FilteredComplex.StageCohomology.eventuallyVanishesAbove
#check FilteredComplex.StageCohomology.eventuallyStabilizesBelow

/- Standard acyclicity and quasi-isomorphism formulations imply the stagewise criteria. -/

/- Lemma 12.24.13 (1) [0BK5]: the page-one tail of every associated spectral sequence is bounded. -/

/- Lemma 12.24.13 (2) [0BK5]: every induced cohomology filtration is finite. -/

/- Lemma 12.24.13 (3) [0BK5]: every associated spectral sequence converges to cohomology. -/

