/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.Torsion.Localization

@[expose] public section

universe u v

/- Lemma 16.10.1 (Ogoma): the source specialization concerns a finite module
over a Noetherian ring; the reusable owner only asks that the module itself be
Noetherian. -/

#check @Module.IsTorsionStable
