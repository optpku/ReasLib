/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Basic

/-!
# Consecutive Stages of Abelian Filtered Objects

This file provides the canonical short exact row for consecutive filtration stages and the
stagewise isomorphism criteria used in finite-filtration arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable [Abelian C]
variable {A B : DecreasingFilteredObject C}

/-- The canonical short complex from the `(p + 1)`-st filtration stage through the `p`-th stage
to the `p`-th graded piece. -/
abbrev stageShortComplex (X : DecreasingFilteredObject C) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (X.filtration.succInclusion p)
    (cokernel.π (X.filtration.succInclusion p))
    (cokernel.condition (X.filtration.succInclusion p))

namespace StageMap

end StageMap

namespace Stage

end Stage

namespace StageMap

namespace IsIso

end IsIso

namespace GradedPiece

end GradedPiece

namespace IsIso

end IsIso
end StageMap

end DecreasingFilteredObject.Hom

end CategoryTheory
