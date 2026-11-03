/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 47.26.2: under any of the stated syntomic, faithfully flat local complete
intersection, or faithfully flat finite-type Gorenstein-fibre hypotheses, a complex is
dualizing exactly when its derived extension of scalars is dualizing. -/

