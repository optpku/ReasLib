/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation.AdicCohomology
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ModuleCat.SupportedOn
open scoped ZeroObject

noncomputable section

universe u

/- Lemma 52.10.6 (1): in Situation 52.10.1, the inverse systems of supported local
cohomology modules of the adic stages are pro-zero in every degree `i ≤ s`. -/

/- Lemma 52.10.6 (2): in Situation 52.10.1, the images in degree `s + 1` eventually
map injectively into one fixed stage of the supported local-cohomology tower. -/

