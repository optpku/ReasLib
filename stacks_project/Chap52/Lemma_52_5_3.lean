/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.LocalCohomology.EssentiallyConstant

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 52.5.3: if the local cohomology of a finite module over a Noetherian local ring is
isomorphic through the induced comparison to the inverse limit of the local cohomology of a
sequential system of finite modules, then the induced cone is essentially constant. -/

