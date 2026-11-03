/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Cohomology
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.7.1

Injective module sheaves and cohomology on a localized ringed site are owned by the generic
`SheafOfModules.Localization` API.  The chapter entry keeps only the source-facing recalls.
-/

open SheafOfModules.Localization
open SheafOfModules.Localization.Cohomology

