/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.NegStage

/-!
# Arithmetic API for negative filtration indices

The negative-stage construction uses one fixed embedding of `ℕ` into the
negative integers.  These small computation and order lemmas keep clients
from repeating coercion-heavy integer arithmetic at every tower boundary.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.FilteredComplex.NegStage

end CategoryTheory.FilteredComplex.NegStage
