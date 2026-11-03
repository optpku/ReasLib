/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DerivedTensorChangeOfRings

noncomputable section

universe u

open scoped TensorProduct

/- Lemma 47.27.6: the derived tensor product of relative dualizing complexes for two
successive flat finitely presented ring maps is relative dualizing for their composite. -/

