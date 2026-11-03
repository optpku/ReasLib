/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.RingHom.IndSmooth.Prod
public import ReasLib.RingTheory.Regular.RingMap

@[expose] public section

universe u₁ v₁ u₂ v₂

/- Lemma 16.8.2: PT is preserved by binary products for two regular maps of
Noetherian rings as in Situation 16.8.1.  The shared closure theorem itself
does not require the ambient Noetherian or regularity assumptions. -/
