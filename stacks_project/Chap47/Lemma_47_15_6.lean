/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DerivedTensorWithAlgebra

noncomputable section

universe u

/- Lemma 47.15.6: derived extension of a dualizing complex over a Noetherian commutative
ring `A` to `Localization S` is a dualizing complex over `Localization S`. -/

