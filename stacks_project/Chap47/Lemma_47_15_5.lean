/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Uniqueness
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DerivedCategory.DerivedTensor.Right.Monoidal
open scoped MonoidalCategory

universe u

/- Lemma 47.15.5: Any two dualizing complexes over a Noetherian commutative ring differ,
up to isomorphism in the derived category, by tensoring with an invertible object. -/

