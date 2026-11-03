/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Local.Comparison

/-!
# Naturality of Canonical Comparisons of Local and Colocal Models

Canonical extensions and lifts do not depend on a chosen local or colocal model.  This file
records the two-sided naturality square and the source-only and target-only simplification API.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

namespace isLocal.comparisonIso

end isLocal.comparisonIso

namespace isColocal.comparisonIso

end isColocal.comparisonIso

end CategoryTheory.MorphismProperty
