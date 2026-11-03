/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Local

/-!
# Canonical Comparisons Between Local and Colocal Models

Two local targets reached from the same object by morphisms in a fixed morphism property are
canonically isomorphic.  Dually, two colocal sources mapping to the same object are canonically
isomorphic.  The comparison maps are the canonical extension and lifting operations.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

namespace isLocal

namespace comparisonIso

end comparisonIso

end isLocal

namespace isColocal

namespace comparisonIso

end comparisonIso

end isColocal

end CategoryTheory.MorphismProperty
