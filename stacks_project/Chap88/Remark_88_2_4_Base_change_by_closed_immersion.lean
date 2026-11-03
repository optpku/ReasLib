/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.ClosedImmersion

open CategoryTheory

universe u

/- Remark 88.2.4 (Base change by closed immersion). For a Noetherian ring `A`,
ideals `I` and `a`, and an ideal `Ibar` cofinal with the image of `I` in `A ⧸ a`,
completed tensor base change is naturally isomorphic to `B ↦ B ⧸ aB`. -/

