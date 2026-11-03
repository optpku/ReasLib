/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.GradedObject.KoszulBraiding
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.GradedObject.Monoidal

open CategoryTheory MonoidalCategory

variable {F : Type u} [Field F]

/- Example 12.17.4: graded vector spaces carry the explicit Koszul symmetric structure.  It is
kept as a value because the unsigned pointwise braiding is a second coherent choice. -/

/- On homogeneous tensors the shared braiding is the signed ordinary swap. -/

end CategoryTheory.GradedObject.Monoidal
