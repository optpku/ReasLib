/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Transitivity
import StacksCheckRecall

@[expose] public section

/-! Lemma 17.28.14 (0H79): for composable morphisms X ⟶ Y ⟶ S of ringed spaces, the canonical
sequence f^* Ω[Y/S] ⟶ Ω[X/S] ⟶ Ω[X/Y] ⟶ 0 is exact. -/

#check @AlgebraicGeometry.RingedSpace.Hom.Differentials.Transitivity.IsProjection

