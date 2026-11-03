/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.EilenbergWatts.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Remark 56.3.4: composable Eilenberg--Watts kernels correspond to the composite functor. -/

/- Remark 56.3.4, as data: the canonical identification of `F ⋙ F'` with tensoring by the
balanced tensor `K ⊗_B K'`, built from given identifications `F ≅ - ⊗_A K` and `F' ≅ - ⊗_B K'`. -/

